"""XLF QA Checker: XLIFF 1.2 and 2.0 localization checks with safe auto-fixes."""
import csv, html, json, queue, re, threading
import tkinter as tk
import xml.parsers.expat
from collections import Counter
from pathlib import Path
from tkinter import filedialog, messagebox, ttk

CODE_TAGS = {"ph", "bpt", "ept", "it"}  # their content is markup, not visible text
INLINE_TAGS = CODE_TAGS | {"g", "x", "bx", "ex", "pc", "sc", "ec"}
URL = re.compile(r"(?i)\b(?:https?://|ftp://|mailto:)[^\s<>{}\[\]\"'“”’…\u3000-\u30ff\u4e00-\u9fff\uac00-\ud7af\uff00-\uffef]+")
PRINTF = re.compile(r"%(?:\d+\$)?[-+#0]*\d*(?:\.\d+)?(?:ld|lu|[sdif@])")


def protected(braces):
    return re.compile("|".join([URL.pattern[4:], braces, PRINTF.pattern, r"&lt;.*?&gt;", r"<[^<>]*>", r"&#?\w+;(?<!&apos;)(?<!&#39;)(?<!&#x27;)",
                                r"(?<![\w.])-(?=\d)", r"\b(?=[\w-]*\d)\w+(?:-\w+)+"]), re.I | re.S)


PROTECTED = protected(r"\{[^{}]*\}")
PROTECTED_ICU = protected(r"\{\s*[\w.-]*\s*\}|\{\s*[\w.-]+\s*,\s*\w+\s*,(?:\s*offset:\d+)?|=\d+|'(?=[{}#'])|(?<=[{}#'])'")
THEMES = {False: dict(bg="#eef1f5", panel="#ffffff", fg="#17202b", accent="#1f5fbf", on="#ffffff", line="#c7cfda", fail="#b3261e", warn="#9a5b00"),
          True: dict(bg="#161b22", panel="#212833", fg="#e6ebf2", accent="#6ea8fe", on="#0d1420", line="#3a4454", fail="#ff8a80", warn="#f2b85c")}


def encoding_of(data):
    if data[:2] in (b"\xff\xfe", b"\xfe\xff"):
        return "utf-16-le" if data[:2] == b"\xff\xfe" else "utf-16-be"
    found = re.match(rb"(?:\xef\xbb\xbf)?<\?xml[^>]*encoding=[\"']([\w-]+)", data)
    return found.group(1).decode() if found else "utf-8"


def parse(data):
    """Read segments and remember where visible target text sits in the file."""
    parser = xml.parsers.expat.ParserCreate()
    segments, stack, events = [], [], []
    state = {"segment": None, "side": None, "file": ("", ""), "root": None, "unit": ""}

    def mark(*_, kind=None):
        events.append((parser.CurrentByteIndex, kind))

    def start(tag, attrs):
        mark()
        name = tag.split(":")[-1]
        parent = stack[-1] if stack else None
        stack.append(name)
        if state["root"] is None:
            if name != "xliff":
                raise ValueError("The document root is not <xliff>.")
            state["root"] = (attrs.get("srcLang", ""), attrs.get("trgLang", ""))
        if name == "file":
            state["file"] = (attrs.get("source-language", state["root"][0]), attrs.get("target-language", state["root"][1]))
        if name == "unit":
            state["unit"] = attrs.get("id", "")
        if name in ("trans-unit", "segment"):
            seg_id = attrs.get("id", "(no id)") if name == "trans-unit" else f"{state['unit']}/{attrs.get('id', len(segments) + 1)}"
            state["segment"] = dict(id=seg_id, lang=state["file"][1], translate=attrs.get("translate") != "no",
                                    source="", target=None, runs=[], tags={"source": Counter(), "target": Counter()},
                                    code={"source": "", "target": ""})
            segments.append(state["segment"])
        segment = state["segment"]
        if segment and name in ("source", "target") and parent in ("trans-unit", "segment"):
            state["side"] = name
            if name == "target":
                segment["target"] = ""
        elif segment and state["side"]:
            if name in INLINE_TAGS:
                segment["tags"][state["side"]][f"{name} {attrs.get('id', attrs.get('rid', ''))}"] += 1
            segment["code"][state["side"]] += " " + " ".join(v for k, v in attrs.items() if k.split(":")[-1] in ("href", "url"))

    def end(tag):
        mark()
        name = stack.pop()
        if state["side"] == name and stack and stack[-1] in ("trans-unit", "segment"):
            state["side"] = None
        if name in ("trans-unit", "segment"):
            state["segment"] = None

    def text(value):
        segment, side = state["segment"], state["side"]
        visible = not CODE_TAGS.intersection(stack)
        mark(kind=("text", len(segments) - 1) if side == "target" and visible else None)
        if segment and side:
            if visible:
                segment[side] += value
            else:
                segment["code"][side] += value

    parser.StartElementHandler, parser.EndElementHandler, parser.CharacterDataHandler = start, end, text
    parser.CommentHandler = parser.ProcessingInstructionHandler = parser.DefaultHandler = mark
    parser.StartCdataSectionHandler = parser.EndCdataSectionHandler = mark
    parser.Parse(data, True)
    events.append((len(data), None))
    index = 0
    while index < len(events) - 1:  # join neighbouring pieces, such as text split by &amp;
        begin, kind = events[index]
        index += 1
        if kind:
            while events[index][1] == kind:
                index += 1
            segments[kind[1]]["runs"].append((begin, events[index][0]))
    if not segments:
        raise ValueError("No segments were found.")
    return segments


def fix_text(raw, apostrophe, virgo, spaced_only, codes=True, icu=False):
    """Change punctuation, leaving links, placeholders, tags and codes alone."""
    def fix(part):
        if virgo:
            part = part.replace("...", "&#8230;" if codes else "…")
            part = re.sub(r"(?<= )-(?= )" if spaced_only else "-", "&#8211;" if codes else "–", part)
        if apostrophe:
            part = re.sub(r"'|&apos;|&#39;|&#x27;", "’", part)
        return part

    result, last = "", 0
    for match in (PROTECTED_ICU if icu else PROTECTED).finditer(raw):
        result += fix(raw[last:match.start()]) + match[0]
        last = match.end()
    return result + fix(raw[last:])


# ---------------- Client rules: Adobe DC checklist ----------------
ICU_EDITOR = "https://format-message.github.io/icu-message-format-for-translators/editor.html"
ICU_START = re.compile(r"\{\s*\w+\s*,\s*(?:plural|select|selectordinal)\s*,")
BRACES = re.compile(r"\{[^{}]*\}")
ENTITY = re.compile(r"&(?:[A-Za-z]\w*|#\d+|#x[0-9A-Fa-f]+);")
QUOTE_MARKS = '"“”„‟«»「」『』＂'
GO_URL = re.compile(r"(?i)//go\.|/go/")
DEFAULT_RULES = {"dnt": ["Adobe", "Acrobat"], "terms": ["Knowledge Base", "Analyzer"], "scope_locales": [],
                 "apostrophe_locales": ["it-IT", "ca-ES"], "case_sensitive": True, "spaced_hyphens_only": False,
                 "quotes": {"da-DK": '""', "de-DE": "„“", "es-ES": "“”", "fi-FI": "””", "fr-FR": "«»", "is-IS": "„“",
                            "it-IT": "“”", "ja-JP": "「」", "nb-NO": "“”", "nl-NL": '""', "pt-BR": "“”", "sv-SE": "””"}}


def locale_key(lang):
    parts = lang.replace("_", "-").split("-")
    return "-".join([parts[0].lower(), *(p.upper() for p in parts[1:])])


def term_pattern(term, rules):
    plural = term.endswith("(s)")
    body = r"\s+".join(map(re.escape, term.removesuffix("(s)").split()))
    return re.compile(rf"(?<![A-Za-z0-9_]){body}{'s?' if plural else ''}(?![A-Za-z0-9_])", 0 if rules["case_sensitive"] else re.I)


def urls(text):
    found = []
    for url in URL.findall(text):
        url = url.rstrip(".,;:!?")
        while url.endswith(")") and url.count(")") > url.count("("):
            url = url[:-1]
        found.append(url)
    return Counter(found)


def localized_url(url, lang):
    """GO links take the region suffix, such as _dk for da-DK. Others stay as they are."""
    region = locale_key(lang).partition("-")[2].lower()
    if not GO_URL.search(url) or not region or lang.lower().startswith("en"):
        return url
    base, mark, rest = re.match(r"([^?#]*)([?#]?)(.*)", url).groups()
    slash = "/" if base.endswith("/") else ""
    return re.sub(r"_[a-z]{2}$", "", base.rstrip("/")) + "_" + region + slash + mark + rest


def space_terms(text, finnish):
    """PDF Space(s) and Space(s) keep the source form. Finnish may inflect them."""
    ending = r"\w*" if finnish else r"s?(?![A-Za-z])"
    pdf = re.compile(r"(?<![A-Za-z])PDF\s+Space" + ending)
    single = re.compile(r"(?<![A-Za-z])Space" + ending)
    result = {}
    for label, pattern in (("PDF Space(s)", pdf), ("Space(s)", single)):
        found = [" ".join(m.split()) for m in pattern.findall(text)]
        result[label] = Counter([label] * len(found) if finnish else found)
        text = pattern.sub(" ", text)
    return result


def parse_icu(text):
    """Return (arguments, keys per argument). Raise ValueError on broken syntax."""
    args, keys, position = Counter(), {}, 0

    def message(nested):
        nonlocal position
        while position < len(text):
            char = text[position]
            if char == "'" and text[position + 1:position + 2] in ("{", "}", "#"):
                end = text.find("'", position + 2)
                position = len(text) if end < 0 else end + 1
            elif char == "{":
                argument()
            elif char == "}":
                if nested:
                    return
                raise ValueError("extra }")
            else:
                position += 1
        if nested:
            raise ValueError("missing }")

    def expect(pattern):
        nonlocal position
        found = re.compile(pattern).match(text, position)
        if not found:
            raise ValueError(f"unexpected text near character {position + 1}")
        position = found.end()
        return found

    def argument():
        nonlocal position
        head = expect(r"\{\s*([\w.-]+)\s*(?:,\s*(\w+)\s*)?")
        name, kind = head[1], head[2] or "text"
        args[(name, kind)] += 1
        if kind in ("plural", "select", "selectordinal"):
            expect(r",\s*(?:offset:\s*\d+\s*)?")
            while not text.startswith("}", position):
                key = expect(r"(=\d+|\w+)\s*\{")[1]
                keys.setdefault((name, kind), set()).add(key)
                message(True)
                expect(r"\}\s*")
        else:
            expect(r"(?:,[^{}]*)?(?=\})")
        expect(r"\}")

    message(False)
    return args, keys


def check_icu(source, target, lang):
    """Yield (check, ok, details, level) for an ICU message."""
    try:
        source_args, source_keys = parse_icu(source)
        target_args, target_keys = parse_icu(target)
    except ValueError as error:
        yield "ICU syntax", False, f"Broken ICU string: {error}.", "FAIL"
        return
    same = set(source_args) == set(target_args)
    yield "ICU variables and keywords", same, "Match the source." if same else "Variables or keywords differ from the source.", "FAIL"
    language = lang.lower()[:2]
    needed = {"other"} if language == "ja" else {"one", "other"}
    allowed = needed | ({"many"} if language in ("es", "fr", "it", "pt", "ca") else set())
    for (name, kind), found in target_keys.items():
        words = {k for k in found if not k.startswith("=")}
        if kind == "select" and found != source_keys.get((name, kind)):
            yield "ICU select keys", False, f"{name}: select keys must not be translated or removed.", "FAIL"
        if kind == "plural" and (needed - words or words - allowed):
            yield "ICU plural forms", False, f"{name}: expected {', '.join(sorted(needed))}; found {', '.join(sorted(words))}.", "FAIL" if needed - words else "WARN"
    if ICU_START.search(source):
        yield "ICU grammar review", False, f"Check the grammar and send for review if wrong: {ICU_EDITOR}", "WARN"


def check_quotes(source, target, pair):
    clean = lambda s: [c for c in re.sub(r"<[^<>]*>", " ", s) if c in QUOTE_MARKS]
    before, after = clean(source), clean(target)
    if not before and not after:
        return None
    wrong = sorted({c for c in after if c not in pair})
    if wrong:
        return False, f"Use {pair[0]} {pair[1]}. Found: {' '.join(wrong)}", "FAIL"
    paired = len(after) % 2 == 0 if pair[0] == pair[1] else after.count(pair[0]) == after.count(pair[1])
    ok = paired and len(before) == len(after)
    return ok, "Quotation marks are correct." if ok else f"Source has {len(before)} marks, target has {len(after)}.", "WARN"


def analyse(path, rules, virgo, excluded=frozenset()):
    """Return (rows, changes, patched bytes, segment count) for one file."""
    data = Path(path).read_bytes()
    encoding, segments = encoding_of(data), parse(data)
    rows, changes, edits, seen, skipped = [], [], [], {}, set()
    apostrophes = {locale_key(l) for l in rules["apostrophe_locales"]}
    scope = {locale_key(l) for l in rules["scope_locales"]}

    def add(segment, check, ok, details, level="FAIL", target=None):
        rows.append(dict(file=Path(path).name, path=str(path), language=segment["lang"] or "Unknown", segment_id=segment["id"],
                         check=check, status="PASS" if ok else level, details=details, source=segment["source"],
                         target=(segment["target"] or "") if target is None else target))

    def compare(segment, check, source, target, level="FAIL", hint=""):
        if source or target:
            show = lambda c: ", ".join(f"{k} ×{v}" for k, v in c.items()) or "none"
            ok = source == target
            add(segment, check, ok, f"Expected: {show(source)}. Found: {show(target)}." + ("" if ok else hint), level, final)

    for segment in segments:
        source, final, lang = segment["source"], segment["target"], segment["lang"]
        key = locale_key(lang)
        if scope and key not in scope:
            if key not in skipped:
                skipped.add(key)
                add(segment, "Language not in scope", False, "Skipped. Do not publish this language.", "WARN")
            continue
        if final is None or not final.strip() and not segment["tags"]["target"]:
            if source.strip() and segment["translate"]:
                add(segment, "Missing or empty target", False, "No translation.")
            continue
        apostrophe, icu = key in apostrophes, bool(ICU_START.search(source) or ICU_START.search(final))
        for begin, stop in segment["runs"]:
            raw = data[begin:stop].decode(encoding)
            cdata = data[:begin].endswith("<![CDATA[".encode(encoding))  # a code would show as text there
            new = fix_text(raw, apostrophe, virgo, rules["spaced_hyphens_only"], not cdata, icu)
            if new != raw:
                change = (str(path), begin)
                changes.append(dict(key=change, file=Path(path).name, segment_id=segment["id"], before=raw, after=new, on=change not in excluded))
                if change not in excluded:
                    edits.append((begin, stop, new))
                    final = final.replace(html.unescape(raw), html.unescape(new), 1)
        if apostrophe or virgo:
            ok = fix_text(final, apostrophe, virgo, rules["spaced_hyphens_only"], False, icu) == final
            add(segment, "Punctuation style", ok, "Style is correct." if ok else "Straight punctuation remains.", target=final)

        # Terms (links are checked separately)
        src, tgt = URL.sub(" ", source), URL.sub(" ", final)
        source_spaces = space_terms(src, False)
        finnish = key.startswith("fi")
        if finnish:
            source_spaces = {k: Counter([k] * sum(v.values())) for k, v in source_spaces.items()}
        target_spaces = space_terms(tgt, finnish)
        for label in source_spaces:
            compare(segment, f"DNT: {label}", source_spaces[label], target_spaces[label], hint=" Keep the source form; 'Student' may be translated.")
        for names, prefix, level in ((rules["dnt"], "DNT", "FAIL"), (rules["terms"], "Checklist term", "WARN")):
            for term in names:
                if "Space" in term:
                    continue  # handled above
                pattern = term_pattern(term, rules)
                a, b = len(pattern.findall(src)), len(pattern.findall(tgt))
                if a or b:
                    add(segment, f"{prefix}: {term}", a == b, f"Expected {a}; found {b}.", level, final)

        # Links, braces, entities, quotes, ICU
        everything = source + " " + segment["code"]["source"], final + " " + segment["code"]["target"]
        expected = Counter()
        for url, count in urls(everything[0]).items():
            expected[localized_url(url, lang)] += count
        compare(segment, "Hyperlinks", expected, urls(everything[1]), hint=" GO links need the _xx suffix; other links stay unchanged.")
        compare(segment, "HTML entities", Counter(ENTITY.findall(everything[0])), Counter(ENTITY.findall(everything[1])))
        if icu:
            for check, ok, details, level in check_icu(source, final, lang):
                add(segment, check, ok, details, level, final)
        else:
            compare(segment, "Curly bracket terms", Counter(BRACES.findall(source)), Counter(BRACES.findall(final)), hint=" If in doubt, check with the PM or linguists.")
            compare(segment, "Curly brackets", Counter(c for c in source if c in "{}"), Counter(c for c in final if c in "{}"))
        pair = rules["quotes"].get(key)
        result = pair and check_quotes(source, final, pair)
        if result:
            add(segment, "Quotation marks", *result, final)

        # General checks
        compare(segment, "Printf placeholders", Counter(PRINTF.findall(source)), Counter(PRINTF.findall(final)))
        compare(segment, "Inline tags", segment["tags"]["source"], segment["tags"]["target"])
        numbers = lambda s: Counter(re.sub(r"\D", "", n) for n in re.findall(r"\d+(?:[.,\u00a0\u202f]\d+)*", ENTITY.sub(" ", URL.sub(" ", s))))
        compare(segment, "Numbers", numbers(source), numbers(final), "WARN")
        if "  " in final and "  " not in source or (source[:1].isspace(), source[-1:].isspace()) != (final[:1].isspace(), final[-1:].isspace()):
            add(segment, "Extra or missing spaces", False, "Spacing differs from the source.", "WARN", final)
        if segment["translate"] and source == final and re.search(r"[^\W\d_]{4,}", source):
            add(segment, "Untranslated", False, "Target is the same as the source.", "WARN", final)
        first = seen.setdefault((lang, source), (final, segment["id"]))
        if first[0] != final:
            add(segment, "Inconsistent translation", False, f"Differs from segment {first[1]}: {first[0]}", "WARN", final)

    patched = data
    for begin, stop, new in sorted(edits, reverse=True):
        patched = patched[:begin] + new.encode(encoding) + patched[stop:]
    if edits:
        parse(patched)  # never offer a file that no longer parses
    return rows, changes, patched, len(segments)


def lock_columns(tree):
    """Stop column borders from being dragged."""
    def block(event):
        if tree.identify_region(event.x, event.y) == "separator":
            return "break"

    for event in ("<Button-1>", "<B1-Motion>", "<Double-1>", "<Motion>"):
        tree.bind(event, block, add="+")


def write_csv(path, rows, fields):
    with open(path, "w", newline="", encoding="utf-8-sig") as handle:
        writer = csv.DictWriter(handle, fields, extrasaction="ignore")
        writer.writeheader()
        for row in rows:  # a leading quote stops spreadsheet formulas
            writer.writerow({k: "'" + v if isinstance(v, str) and v.startswith(("=", "+", "-", "@")) else v for k, v in row.items()})


class App:
    def __init__(self, root):
        self.root, self.dark, self.busy = root, False, False
        self.files, self.results, self.changes, self.patched, self.excluded = [], [], [], {}, set()
        self.rules = json.loads(json.dumps(DEFAULT_RULES))
        self.events, self.stop = queue.Queue(), threading.Event()
        self.virgo, self.search = tk.BooleanVar(), tk.StringVar()
        self.show = tk.StringVar(value="Issues only")
        self.status = tk.StringVar(value="Add XLF files, then run the checks.")
        root.title("Adobe DC - XLF QA Checker")
        root.geometry("1100x760")
        root.minsize(940, 620)
        self.build()
        self.theme()
        self.search.trace_add("write", lambda *_: self.fill())
        self.virgo.trace_add("write", lambda *_: self.reset())
        root.after(80, self.poll)

    def button(self, parent, text, command, lock=True, **options):
        widget = ttk.Button(parent, text=text, command=command, **options)
        widget.pack(side="left", padx=(0, 8))
        if lock:
            self.locked.append(widget)
        return widget

    def build(self):
        main = ttk.Frame(self.root, padding=16)
        main.pack(fill="both", expand=True)
        self.locked = []
        top, bar, filters, actions = (ttk.Frame(main) for _ in range(4))
        top.pack(fill="x")
        ttk.Label(top, text="Adobe DC - XLF QA Checker", font=("Segoe UI Semibold", 18)).pack(side="left")
        link = ttk.Label(top, text="Help me understand this tool", style="Link.TLabel", cursor="hand2")
        link.pack(side="right")
        link.bind("<Button-1>", self.help)
        bar.pack(fill="x", pady=10)
        self.button(bar, "Add files", self.add_files)
        self.button(bar, "Add folder", self.add_folder)
        self.button(bar, "Clear", self.clear)
        self.button(bar, "Run QA checks", self.run, style="Accent.TButton")
        self.button(bar, "Rules", self.edit_rules)
        self.button(bar, "Client checklist", self.checklist, lock=False)
        self.theme_button = ttk.Button(bar, command=self.toggle)
        self.theme_button.pack(side="right")
        filters.pack(fill="x", pady=(0, 8))
        virgo = ttk.Checkbutton(filters, text="Virgo Android / Release (en dash and ellipsis)", variable=self.virgo)
        virgo.pack(side="left")
        self.locked.append(virgo)
        ttk.Entry(filters, textvariable=self.search, width=24).pack(side="right")
        ttk.Label(filters, text="Search").pack(side="right", padx=8)
        box = ttk.Combobox(filters, textvariable=self.show, values=["Issues only", "FAIL", "WARN", "PASS", "All"], state="readonly", width=12)
        box.pack(side="right")
        box.bind("<<ComboboxSelected>>", lambda _: self.fill())
        ttk.Label(main, justify="left", text="Virgo-Android tasks: tick the Virgo box, then click Run QA checks.\n"
                  '•  Replace "-" with an en dash, character code &#8211;\n'
                  '•  Replace "..." with an ellipsis, character code &#8230;').pack(anchor="w", pady=(0, 8))
        table = ttk.Frame(main)
        table.pack(fill="both", expand=True)
        self.tree = ttk.Treeview(table, columns=("language", "file", "segment_id", "check", "status", "details"), show="headings")
        for name, width in zip(self.tree["columns"], (80, 180, 90, 180, 65, 380)):
            self.tree.heading(name, text=name.replace("_id", " ID").title())
            self.tree.column(name, width=width, stretch=name == "details")
        scroll = ttk.Scrollbar(table, command=self.tree.yview)
        self.tree.configure(yscrollcommand=scroll.set)
        scroll.pack(side="right", fill="y")
        self.tree.pack(fill="both", expand=True)
        self.tree.bind("<<TreeviewSelect>>", self.detail)
        lock_columns(self.tree)
        self.details = tk.StringVar()  # full text, since the columns cannot be widened
        ttk.Label(main, textvariable=self.details, wraplength=900, justify="left").pack(anchor="w", pady=(6, 0))
        pair = ttk.Frame(main)
        pair.pack(fill="x", pady=8)
        self.texts = []
        for column, title in enumerate(("Source", "Target")):
            pair.columnconfigure(column, weight=1, uniform="half")
            ttk.Label(pair, text=title).grid(row=0, column=column, sticky="w")
            box = tk.Text(pair, height=4, wrap="word", relief="flat", padx=8, pady=4, state="disabled")
            box.grid(row=1, column=column, sticky="ew", padx=(0, 8))
            self.texts.append(box)
        actions.pack(fill="x")
        self.button(actions, "Review changes and save", self.review)
        self.button(actions, "Export report", self.export)
        self.cancel = self.button(actions, "Cancel", self.stop.set, lock=False, state="disabled")
        ttk.Button(actions, text="Exit application", command=self.root.destroy).pack(side="right")
        self.progress = ttk.Progressbar(main)
        self.progress.pack(fill="x", pady=8)
        ttk.Label(main, textvariable=self.status).pack(anchor="w")

    def theme(self):
        c = self.colors = THEMES[self.dark]
        style = ttk.Style()
        style.theme_use("clam")
        self.root.configure(bg=c["bg"])
        style.configure(".", background=c["bg"], foreground=c["fg"], bordercolor=c["line"], lightcolor=c["line"], darkcolor=c["line"], troughcolor=c["panel"], font=("Segoe UI", 10))
        style.configure("TButton", background=c["panel"], padding=(10, 6))
        style.map("TButton", background=[("active", c["line"])])
        style.configure("Accent.TButton", background=c["accent"], foreground=c["on"])
        style.map("Accent.TButton", background=[("active", c["accent"])])
        style.configure("TEntry", fieldbackground=c["panel"], insertcolor=c["fg"])
        style.configure("TCombobox", fieldbackground=c["panel"], background=c["panel"], arrowcolor=c["fg"])
        style.map("TCombobox", fieldbackground=[("readonly", c["panel"])], foreground=[("readonly", c["fg"])])
        style.map("TCheckbutton", background=[("active", c["bg"])])
        style.configure("Treeview", background=c["panel"], fieldbackground=c["panel"], rowheight=25)
        style.map("Treeview", background=[("selected", c["accent"])], foreground=[("selected", c["on"])])
        style.configure("Treeview.Heading", background=c["bg"])
        style.map("Treeview.Heading", background=[("active", c["bg"])])
        style.configure("Horizontal.TProgressbar", background=c["accent"])
        style.configure("Link.TLabel", foreground=c["accent"], font=("Segoe UI", 10, "underline"))
        self.tree.tag_configure("FAIL", foreground=c["fail"])
        self.tree.tag_configure("WARN", foreground=c["warn"])
        for box in self.texts:
            box.configure(bg=c["panel"], fg=c["fg"])
        self.theme_button.configure(text="Light mode" if self.dark else "Dark mode")

    def toggle(self):
        self.dark = not self.dark
        self.theme()

    def window(self, title):
        window = tk.Toplevel(self.root, bg=self.colors["bg"])
        window.title(title)
        window.transient(self.root)
        window.wait_visibility()
        window.grab_set()
        return window

    def reset(self):
        """Drop old results so they can never be saved again."""
        self.results, self.changes, self.patched, self.excluded = [], [], {}, set()
        self.fill()

    def add(self, paths):
        self.files = list(dict.fromkeys([*self.files, *map(Path, paths)]))
        self.reset()
        self.status.set(f"{len(self.files)} file(s) selected.")

    def add_files(self):
        self.add(filedialog.askopenfilenames(filetypes=[("XLIFF", "*.xlf *.xliff *.xml"), ("All files", "*.*")]))

    def add_folder(self):
        folder = filedialog.askdirectory()
        if folder:
            self.add(sorted(p for p in Path(folder).rglob("*") if p.suffix.lower() in (".xlf", ".xliff")))

    def clear(self):
        self.files = []
        self.reset()
        self.status.set("Ready.")

    def run(self):
        if not self.files:
            messagebox.showwarning("No files", "Add at least one XLF file.")
            return
        self.results, self.changes, self.patched = [], [], {}
        self.busy = True
        self.stop.clear()
        self.progress.configure(value=0, maximum=len(self.files))
        for widget in self.locked:
            widget.configure(state="disabled")
        self.cancel.configure(state="normal")
        args = (list(self.files), json.loads(json.dumps(self.rules)), self.virgo.get(), set(self.excluded))
        threading.Thread(target=self.work, args=args, daemon=True).start()

    def work(self, files, rules, virgo, excluded):
        for number, path in enumerate(files, 1):
            if self.stop.is_set():
                break
            try:
                self.events.put(("file", number, path, analyse(path, rules, virgo, excluded)))
            except Exception as error:
                self.events.put(("error", number, path, str(error)))
        self.events.put(("done",))

    def poll(self):
        while not self.events.empty():
            kind, *data = self.events.get()
            if kind == "file":
                number, path, (rows, changes, patched, count) = data
                self.results += rows
                self.changes += changes
                if any(c["on"] for c in changes):
                    self.patched[path] = patched
                self.progress["value"] = number
            elif kind == "error":
                number, path, message = data
                self.results.append(dict(file=path.name, path=str(path), language="", segment_id="", check="File could not be read",
                                         status="FAIL", details=message, source="", target=""))
                self.progress["value"] = number
            else:
                self.busy = False
                for widget in self.locked:
                    widget.configure(state="readonly" if isinstance(widget, ttk.Combobox) else "normal")
                self.cancel.configure(state="disabled")
                totals = Counter(r["status"] for r in self.results)
                self.status.set(f"{'Cancelled' if self.stop.is_set() else 'Finished'}: {totals['FAIL']} fail, {totals['WARN']} warnings, "
                                f"{totals['PASS']} pass, {sum(c['on'] for c in self.changes)} proposed fixes.")
                self.fill()
        self.root.after(80, self.poll)

    def fill(self):
        self.tree.delete(*self.tree.get_children())
        wanted, term = self.show.get(), self.search.get().lower()
        for index, row in enumerate(self.results):
            if wanted == "Issues only" and row["status"] == "PASS" or wanted in ("FAIL", "WARN", "PASS") and row["status"] != wanted:
                continue
            if term and term not in " ".join(map(str, row.values())).lower():
                continue
            self.tree.insert("", "end", iid=str(index), values=[row[c] for c in self.tree["columns"]], tags=(row["status"],))
        self.detail()

    def detail(self, event=None):
        chosen = self.tree.selection()
        self.details.set(self.results[int(chosen[0])]["details"] if chosen else "")
        for box, key in zip(self.texts, ("source", "target")):
            box.configure(state="normal")
            box.delete("1.0", "end")
            if chosen:
                box.insert("1.0", self.results[int(chosen[0])][key])
            box.configure(state="disabled")

    def review(self):
        if not self.changes:
            messagebox.showinfo("Nothing to save", "Run the checks first. There are no automatic fixes to save.")
            return
        window = self.window("Review changes")
        tree = ttk.Treeview(window, columns=("use", "file", "segment_id", "before", "after"), show="headings", height=16)
        for name, width in zip(tree["columns"], (50, 160, 80, 330, 330)):
            tree.heading(name, text=name.replace("_id", " ID").title())
            tree.column(name, width=width)
        for index, change in enumerate(self.changes):
            tree.insert("", "end", iid=str(index), values=("Yes" if change["on"] else "No", change["file"], change["segment_id"], change["before"], change["after"]))
        tree.pack(fill="both", expand=True, padx=12, pady=12)
        lock_columns(tree)

        def switch():
            for item in tree.selection():
                self.excluded ^= {self.changes[int(item)]["key"]}
            window.destroy()
            self.run()  # recheck with the new choice
            self.root.after(200, self.reopen)

        row = ttk.Frame(window, padding=(12, 0, 12, 12))
        row.pack(fill="x")
        ttk.Button(row, text="Include / exclude selected", command=switch).pack(side="left")
        ttk.Button(row, text="Save corrected files", style="Accent.TButton", command=lambda: (window.destroy(), self.save())).pack(side="right")

    def reopen(self):
        if self.busy:
            self.root.after(200, self.reopen)
        else:
            self.review()

    def save(self):
        folder = filedialog.askdirectory(title="Folder for corrected files")
        if not folder:
            return
        saved, errors = 0, []
        for path, data in self.patched.items():
            target, number = Path(folder) / f"{path.stem}_QA_Corrected{path.suffix}", 1
            while target.exists():
                target, number = Path(folder) / f"{path.stem}_QA_Corrected_{number}{path.suffix}", number + 1
            try:
                target.write_bytes(data)
                saved += 1
            except OSError as error:
                errors.append(f"{path.name}: {error}")
        messagebox.showinfo("Saved", "\n".join([f"Saved {saved} file(s). Originals were not changed.", *errors]))

    def export(self):
        if not self.results:
            messagebox.showinfo("No results", "Run the checks first.")
            return
        chosen = filedialog.asksaveasfilename(defaultextension=".csv", initialfile="XLF_QA_Report.csv", filetypes=[("CSV", "*.csv")])
        if not chosen:
            return
        path = Path(chosen)
        fixes = [dict(file=c["file"], segment_id=c["segment_id"], check="Auto-fix" if c["on"] else "Auto-fix excluded",
                      status="INFO", source=c["before"], target=c["after"], details="Before and after") for c in self.changes]
        totals = Counter((r["file"], r["language"], r["status"]) for r in self.results)
        summary = [dict(file=f, language=l, status=s, count=n) for (f, l, s), n in sorted(totals.items())]
        try:
            write_csv(path, self.results + fixes, ["file", "language", "segment_id", "check", "status", "details", "source", "target"])
            write_csv(path.with_name(path.stem + "_summary.csv"), summary, ["file", "language", "status", "count"])
            self.status.set(f"Report and summary saved in {path.parent}")
        except OSError as error:
            messagebox.showerror("Report not saved", f"{error}\nClose the file if it is open, then try again.")

    def edit_rules(self):
        window = self.window("Rules")
        body = ttk.Frame(window, padding=16)
        body.pack(fill="both")
        ttk.Label(body, text="Do-not-translate terms, one per line. Add (s) to allow a plural.").pack(anchor="w")
        terms = tk.Text(body, height=10, width=50)
        terms.pack(fill="x", pady=4)
        ttk.Label(body, text="Apostrophe locales, separated by commas").pack(anchor="w")
        locales, case, spaced = tk.StringVar(), tk.BooleanVar(), tk.BooleanVar()
        scope, checklist_terms = tk.StringVar(), tk.StringVar()
        ttk.Entry(body, textvariable=locales).pack(fill="x", pady=4)
        ttk.Label(body, text="Languages in scope, such as da-DK, fr-FR (empty means all)").pack(anchor="w")
        ttk.Entry(body, textvariable=scope).pack(fill="x", pady=4)
        ttk.Label(body, text="Checklist terms to review, separated by commas").pack(anchor="w")
        ttk.Entry(body, textvariable=checklist_terms).pack(fill="x", pady=4)
        ttk.Checkbutton(body, text="Match term capitalisation", variable=case).pack(anchor="w")
        ttk.Checkbutton(body, text="Virgo: replace only hyphens with a space on both sides", variable=spaced).pack(anchor="w")

        def show(rules):
            terms.delete("1.0", "end")
            terms.insert("1.0", "\n".join(rules["dnt"]))
            locales.set(", ".join(rules["apostrophe_locales"]))
            scope.set(", ".join(rules["scope_locales"]))
            checklist_terms.set(", ".join(rules["terms"]))
            case.set(rules["case_sensitive"])
            spaced.set(rules["spaced_hyphens_only"])

        def collect():
            return dict(self.rules, scope_locales=[l.strip() for l in scope.get().split(",") if l.strip()],
                        terms=[t.strip() for t in checklist_terms.get().split(",") if t.strip()], dnt=[t.strip() for t in terms.get("1.0", "end").splitlines() if t.strip() and t.strip() != "(s)"],
                        apostrophe_locales=[l.strip() for l in locales.get().split(",") if l.strip()],
                        case_sensitive=case.get(), spaced_hyphens_only=spaced.get())

        def load():
            path = filedialog.askopenfilename(parent=window, filetypes=[("Profile", "*.json")])
            if path:
                try:
                    show({**DEFAULT_RULES, **json.loads(Path(path).read_text(encoding="utf-8-sig"))})
                except (OSError, ValueError, TypeError) as error:
                    messagebox.showerror("Could not load", str(error), parent=window)

        def save():
            path = filedialog.asksaveasfilename(parent=window, defaultextension=".json", filetypes=[("Profile", "*.json")])
            if path:
                Path(path).write_text(json.dumps(collect(), indent=2), encoding="utf-8")

        def apply():
            self.rules = collect()
            self.reset()
            self.status.set("Rules applied. Run the checks again.")
            window.destroy()

        row = ttk.Frame(body)
        row.pack(fill="x", pady=(10, 0))
        for text, command in (("Load profile", load), ("Save profile", save), ("Apply", apply), ("Cancel", window.destroy)):
            ttk.Button(row, text=text, command=command).pack(side="left", padx=(0, 8))
        show(self.rules)

    def checklist(self):
        window = self.window("Adobe DC checklist")
        text = tk.Text(window, width=88, height=24, wrap="word", padx=12, pady=10, bg=self.colors["panel"], fg=self.colors["fg"])
        text.pack(fill="both", expand=True)
        quotes = "   ".join(f"{k} {v[0]}{v[1]}" for k, v in self.rules["quotes"].items())
        text.insert("1.0", "CHECKED AUTOMATICALLY\n"
                    "• DNT: Adobe, Acrobat.\n• PDF Space(s) and Space(s) stay as in the source (Finnish may inflect them).\n"
                    "• Knowledge Base and Analyzer: counts are compared and flagged for review.\n"
                    "• HTML entities and {curly bracket} terms match the source.\n• ICU syntax, variables, keywords and plural forms.\n"
                    "• Virgo: en dash &#8211; and ellipsis &#8230;\n• Apostrophes become ’ for it-IT and ca-ES.\n"
                    "• GO links take the region suffix (da-DK: _dk); other links stay unchanged.\n• Quotation marks per language:\n"
                    f"  {quotes}\n\nCHECK YOURSELF\n"
                    f"• Set the languages in scope under Rules, and publish only those.\n• ICU grammar: {ICU_EDITOR}\n"
                    "• 'Student' in Student Space(s) may be localized.\n• Ask the PM or linguists about doubtful {terms}.")
        text.configure(state="disabled")

    def help(self, event=None):
        messagebox.showinfo("About this tool", "Checks translated XLIFF files for localization errors.\n\n"
                            "Virgo-Android tasks replace \"-\" with &#8211; and \"...\" with &#8230;\n\n"
                            "1. Add files or a folder.\n2. Tick Virgo if needed.\n3. Run QA checks.\n4. Select a row to compare source and target.\n"
                            "5. Review changes, then save corrected copies.\n\nFAIL needs attention. WARN is worth a look.\n"
                            "Auto-fixes leave links, placeholders, tags and codes alone.")


if __name__ == "__main__":
    window = tk.Tk()
    App(window)
    window.mainloop()
