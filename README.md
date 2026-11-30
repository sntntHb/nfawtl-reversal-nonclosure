# Non-Closure of $`\mathcal{L}(\mathrm{NFA}_{\mathrm{wtl}})`$ under Reversal (`ARXC-30114`)

[![Verify Lean 4 Proof & Independent Verifier](https://github.com/sntntHb/nfawtl-reversal-nonclosure/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/nfawtl-reversal-nonclosure/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24692282.svg)](https://doi.org/10.5281/zenodo.24692282)

- **Zenodo Archive (v1.0.0):** [https://doi.org/10.5281/zenodo.24692282](https://doi.org/10.5281/zenodo.24692282) ([Record 24692282](https://zenodo.org/records/24692282))
- **Concept DOI (all versions):** [https://doi.org/10.5281/zenodo.24692281](https://doi.org/10.5281/zenodo.24692281)

A **pure Lean 4 (`v4.36.0`) core, machine-checked proof** resolving the 14-year-old open problem of Nagy and Otto (2012, *JCSS* 78(3), pp. 780–806), highlighted as the sole remaining open closure entry (`?`) in Table 1 of Kutrib, Malcher, and Wendlandt (*On some Open Problems for Finite Automata with Translucent Input Letters*, NCMA 2026, EPTCS 446, `arXiv:2606.26683v1`):

> **Question:** Is the language family $`\mathcal{L}(\mathrm{NFA}_{\mathrm{wtl}})`$ of returning nondeterministic finite automata with translucent input letters closed under reversal?
>
> **Answer:** **No.**

Specifically, there exists an explicit 6-state, 6-symbol deterministic non-repetitive returning automaton $`M_{\mathrm{witness}} \in \mathrm{DFA}_{\mathrm{wtl}} \subseteq \mathrm{NFA}_{\mathrm{wtl}}`$ whose reversed language $`L(M_{\mathrm{witness}})^R`$ is not accepted by any returning $`\mathrm{NFA}_{\mathrm{wtl}}`$ — and not even by any repetitive returning $`\mathrm{RNFA}_{\mathrm{wtl}}`$ allowing arbitrary endmarker state transitions $`\delta(q, \triangleleft) \subseteq Q`$ and non-empty-tape acceptance on translucent remainders.

---

## Witness Automaton $`M_{\mathrm{witness}}`$

Over $`\Sigma = \{0, 1, \bar{0}, \bar{1}, c, \#\}`$ and $`Q = \{q_0, q_1, q_{10}, q_{11}, q_2, q_f\}`$ ($`\delta_{\triangleleft} = \emptyset`$, $`F_{\triangleleft} = \{q_f\}`$):

| State $`q`$ | Translucent letters $`\tau(q)`$ | Visible transitions $`\delta(q, a)`$ |
|---|---|---|
| $`q_0`$ | $`\{\bar{0}, \bar{1}\}`$ | $`\delta(q_0, 0) = q_1`$ |
| $`q_1`$ | $`\{\bar{0}, \bar{1}, c\}`$ | $`\delta(q_1, 0) = q_{10}`$, $`\delta(q_1, 1) = q_{11}`$, $`\delta(q_1, \#) = q_2`$ |
| $`q_{10}`$ | $`\{0, 1\}`$ | $`\delta(q_{10}, \bar{0}) = q_1`$ |
| $`q_{11}`$ | $`\{0, 1\}`$ | $`\delta(q_{11}, \bar{1}) = q_1`$ |
| $`q_2`$ | $`\emptyset`$ | $`\delta(q_2, c) = q_f`$ |
| $`q_f`$ | $`\emptyset`$ | accepts on empty tape |

- **Reversed acceptance:** $`z_{\mathrm{good}}(s) = \# \cdot s^R \cdot c \cdot 0 \cdot \bar{s}^R \in L(M_{\mathrm{witness}})^R`$ for all $`s \in \{0, 1\}^*`$.
- **Rejection families:** $`z_{\mathrm{bad}}(s) = \# \cdot s^R \cdot 0 \cdot c \cdot \bar{s}^R \notin L(M_{\mathrm{witness}})^R`$, bar-before-$`c`$ shifts $`z' \notin L(M_{\mathrm{witness}})^R`$, and mismatched copies $`z_{\mathrm{mix}}(s, s') \notin L(M_{\mathrm{witness}})^R`$ ($`s \neq s'`$).
- **Separation:** By a uniform prefix-exhaustion/jump dichotomy (`master_split`) and the pigeonhole bound $`2N(N+8) < 2^{N+5}`$ over $`2^{N+5}`$ witness strings of length $`N+7`$, any $`N`$-state returning $`\mathrm{RNFA}_{\mathrm{wtl}}`$ accepting $`z_{\mathrm{good}}(s)`$ must falsely accept some $`z_{\mathrm{mix}}(s_i, s_j)`$.

---

## Repository Contents

- [`NFAwtlReversal.lean`](NFAwtlReversal.lean) — Self-contained Lean 4 (`v4.36.0`) formalization (1,355 lines, zero external imports, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- [`verify_nfawtl_reversal.py`](verify_nfawtl_reversal.py) — Independent Python simulator and exhaustive check (`zGood=511`, `zBad=511`, `zPrime=642`, `zMix=1302`, and all 9,331 words of length $`\le 5`$).
- [`paper/nfawtl_reversal_nonclosure.tex`](paper/nfawtl_reversal_nonclosure.tex) — Standalone LaTeX manuscript.
- [`lean-toolchain`](lean-toolchain), [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json), [`LICENSE`](LICENSE).

## Key Lean 4 Theorems

| Claim | Declaration in `NFAwtlReversal.lean` |
|---|---|
| Automaton & language definitions | `NFAwtl`, `Step`, `Steps`, `Lang`, `LangRev`, `IsNFAwtlLang`, `IsDFAwtlLang` |
| 6-state witness membership | `M_witness`, `M_witness_det`, `M_witness_nonrep`, `witness_in_DFAwtl`, `witness_in_NFAwtl` |
| Acceptance & rejection invariants | `zGood_mem`, `zBad_not_mem`, `noBarAfterC_stepN`, `zPrime_not_mem`, `stateProjInv_stepN`, `zMix_not_mem` |
| Prefix-exhaustion dichotomy | `master_split` |
| Pigeonhole & cardinality bound | `pigeonhole_fin`, `card_bound` |
| Main non-closure theorems | `rev_witness_not_nfawtl`, `nfawtl_not_closed_under_reversal_explicit`, `nfawtl_not_closed_under_reversal` |

---

## Verification

```bash
lean NFAwtlReversal.lean
python verify_nfawtl_reversal.py
```

Expected Python output:

```text
ALL CHECKS PASSED: zGood=511, zBad=511, zPrime=642, zMix=1302, exhaustive length<=5 invariants verified (9331 words).
```

## License

MIT License — see [`LICENSE`](LICENSE).
