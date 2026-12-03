# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-447546`
- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Original Source**: [https://mathoverflow.net/questions/447546](https://mathoverflow.net/questions/447546) (MathOverflow topology counterexample formalized in Lean 4)
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_447546.lean`](lean/OMAStatements/S_mo_447546.lean)
- **Statement Author**: `@AndrewG179` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_447546.main`
- **Verified Resolution**: `OMA.disproof : ¬ (type_of% @OMA.S_mo_447546.main)` (`disproof`)
- **Proof SHA-256**: `0993c9e6726e0509ca3cea41fa4b0333f25d8a2b242bf075cab5df4c53466e5f`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_447546.lean`)

```lean
theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
      [ParacompactSpace X] [ParacompactSpace Y],
      locallyWeaklyContractible X → locallyWeaklyContractible Y →
      ∀ (f : X → Y), IsProperMap f → ∀ (y : Y) (V : Set Y), IsOpen V → y ∈ V →
        ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ U ⊆ V ∧
          sameWeakType (TopCat.of (f ⁻¹' U : Set X)) (TopCat.of (f ⁻¹' {y} : Set X)) := by sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Exact match to OMA.S_mo_447546.main.
- **Proof Technique Summary**: Explicit proper map f(t) = t(sin^2(1/t) + t) on [0,1] -> R refuting local fiber weak homotopy equivalence (378 lines).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-447546.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_447546.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
