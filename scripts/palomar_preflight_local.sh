#!/usr/bin/env bash
# Project-specific guard for intentional Palomar definition holes.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

python3 - <<'PY'
import json
import re
from pathlib import Path

config = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
challenge = Path("Challenge.lean").read_text(encoding="utf-8")
names = config.get("definition_names", [])
errors = []

for full_name in names:
    name = re.escape(full_name.rsplit(".", 1)[-1])
    pattern = re.compile(
        rf"(?ms)^(?:noncomputable\s+)?def\s+{name}\b"
        rf"(?:(?!^(?:def|theorem|structure|inductive|abbrev|namespace|end)\b).)*?"
        rf":=\s*sorry\b"
    )
    if not pattern.search(challenge):
        errors.append(full_name)

if errors:
    print(
        "FAIL: intentional Challenge definition holes must use direct "
        "`:= sorry` bodies so the closure check excludes their values:"
    )
    for name in errors:
        print(f"  {name}")
    raise SystemExit(1)

print(
    f"OK: {len(names)} intentional Challenge definition hole(s) use "
    "direct `:= sorry` bodies."
)
PY
