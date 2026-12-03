# A Formally Verified Counterexample to Local Fiber Weak Homotopy Equivalence for Proper Maps Between Locally Weakly Contractible Spaces

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/locally-weakly-contractible-disproof/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/locally-weakly-contractible-disproof/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24772992.svg)](https://doi.org/10.5281/zenodo.24772992)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972)), `zorda` ([ORCID 0009-0003-7762-847X](https://orcid.org/0009-0003-7762-847X)), `Jasm1ne` ([ORCID 0009-0002-4589-3749](https://orcid.org/0009-0002-4589-3749))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 447546](https://mathoverflow.net/questions/447546) (posed by `user42024`; comments by Connor Malin, John Wiltshire-Gordon, and `mlainz`; formalized in Lean 4 by `@AndrewG179` as `OMA.S_mo_447546.main` in `lefttosolve2/open-math-agents`)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_447546.lean`](lean/OMAStatements/S_mo_447546.lean) (third-party frozen statement by `@AndrewG179`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
      [ParacompactSpace X] [ParacompactSpace Y],
      locallyWeaklyContractible X → locallyWeaklyContractible Y →
      ∀ (f : X → Y), IsProperMap f → ∀ (y : Y) (V : Set Y), IsOpen V → y ∈ V →
        ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ U ⊆ V ∧
          sameWeakType (TopCat.of (f ⁻¹' U : Set X)) (TopCat.of (f ⁻¹' {y} : Set X)) := by sorry
```

## Main Result

We formally disprove `OMA.S_mo_447546.main` (`OMA.disproof`) with an elementary $1$-dimensional counterexample:

- **Ambient spaces:** $X = [0,1]$ (`I01`) and $Y = \mathbb{R}$, both Hausdorff, paracompact, and locally convex (hence locally weakly contractible via straight-line path and loop contractions).
- **Proper continuous map:** $f : [0,1] \to \mathbb{R}$ defined by
  $$f(t) = t\bigl(\sin^2(1/t) + t\bigr) \quad (t > 0), \qquad f(0) = 0,$$
  continuous at $0$ via $|f(x)| \le 2|x|$ on $|x| < 1$ and proper since $[0,1]$ is compact and $\mathbb{R}$ is Hausdorff.
- **Singleton contractible fiber:** $t^2 \le f(t) \le t(1+t)$ gives $f(t) > 0$ on $(0,1]$, so $f^{-1}(\{0\}) = \{0\}$ and $\pi_0(f^{-1}(\{0\}))$ is a subsingleton ($|\pi_0| = 1$).
- **Supremum-oscillation IVT barrier:** For *every* open neighborhood $U \ni 0$ inside $V = (-1/100,\, 1/100)$, let $r = \sup\{t \ge 0 \mid [0, t) \subseteq U\} \in (0, 1/100]$ (so $[0, r) \subseteq U$ and $r \notin U$) and $k = \lfloor 1/(\pi\sqrt{r}) \rfloor + 1$. Then $y_k = \frac{1}{(k+1/2)\pi} < x_k = \frac{1}{k\pi}$ satisfy $f(x_k) = x_k^2 < r < y_k < f(y_k)$, and the Intermediate Value Theorem isolates $z \in (y_k, x_k)$ with $f(z) = r \notin U$, disconnecting $0$ from $x_k$ in $f^{-1}(U)$. Hence $|\pi_0(f^{-1}(U))| \ge 2$, ruling out any zigzag of weak homotopy equivalences (`sameWeakType`) with $f^{-1}(\{0\})$.
- **Asymptotic component explosion:** For symmetric intervals $(-\varepsilon, \varepsilon)$, $|\pi_0(f^{-1}((-\varepsilon, \varepsilon)))| \sim \frac{1}{\pi\varepsilon} - \frac{1}{\pi\sqrt{\varepsilon}} \to \infty$ as $\varepsilon \to 0^+$ ($29$ components at $\varepsilon = 10^{-2}$, $6{,}322$ components at $\varepsilon = 5 \times 10^{-5}$).
- **Kernel Hygiene:** `lean/mo-447546.lean` ($378$ lines, $16{,}322$ bytes, $11$ theorems/lemmas, $3$ definitions/abbreviations, $0$ custom instances; SHA-256 `0993c9e6726e0509ca3cea41fa4b0333f25d8a2b242bf075cab5df4c53466e5f`), zero `sorry`, zero `axiom`, zero `native_decide`.

## Independent Reproduction (< 1 second)

```bash
# 1. Independently verify Lean hygiene, Machin pi enclosure, envelope/fiber bounds,
#    100 high-precision 60-digit IVT barrier witnesses, 12-radius component census,
#    and 20 non-interval open neighborhoods (~0.46s)
python3 scripts/01_verify_artifact.py lean/mo-447546.lean lean/OMAStatements/S_mo_447546.lean reports/verification_report.json


# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_447546
lake env lean mo-447546.lean
```

## Scope & Methodology Disclosure

- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Statement Fidelity**: Exact match to OMA.S_mo_447546.main.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_447546.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade preprint PDF & LaTeX/BibTeX source |
| `lean/mo-447546.lean`, `lean/OMAStatements/S_mo_447546.lean` | Self-contained Lean 4.33.1 disproof & verbatim statement |
| `scripts/01_verify_artifact.py` | Independent stdlib-only 60-digit Decimal + Fraction verifier (0.46s) |
| `scripts/02_prior_art_audit.py` | Primary-source Zenodo / arXiv / OpenAlex / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG previews |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Independent verification, prior-art, & review harness JSON reports |
