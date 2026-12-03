import OMAStatements.S_mo_447546

open Set Topology OMA.S_mo_447546
open scoped Topology.Homotopy

namespace MO447546Proof

private lemma subsingleton_zeroth_of_sameWeakType {A B : TopCat}
    (h : sameWeakType A B) :
    Subsingleton (ZerothHomotopy A) ↔ Subsingleton (ZerothHomotopy B) := by
  induction h with
  | rel X Y hxy =>
    rcases hxy with ⟨f, hbij, _⟩
    constructor
    · intro hX
      refine ⟨fun a b => ?_⟩
      rcases hbij.2 a with ⟨a0, rfl⟩
      rcases hbij.2 b with ⟨b0, rfl⟩
      exact congrArg (pathMap f) (hX.elim a0 b0)
    · intro hY
      refine ⟨fun a b => hbij.1 (hY.elim _ _)⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma weakComparison_unit_of_subsingleton {A : Type} [TopologicalSpace A]
    (hne : Nonempty A) (h0 : Subsingleton (ZerothHomotopy A))
    (hn : ∀ n : ℕ, ∀ x : A, Subsingleton (π_ n A x)) :
    sameWeakType (TopCat.of A) (TopCat.of Unit) := by
  refine Relation.EqvGen.rel _ _ ⟨ContinuousMap.const A (), ?_, ?_⟩
  · refine ⟨fun a b _ => h0.elim a b, fun y => ?_⟩
    rcases hne with ⟨a0⟩
    refine ⟨ZerothHomotopy.mk a0, ?_⟩
    have hUnit : Subsingleton (ZerothHomotopy Unit) := by
      refine ⟨fun p q => ?_⟩
      refine Quotient.inductionOn₂ p q fun x y => ?_
      have : x = y := Subsingleton.elim x y
      subst this
      rfl
    exact hUnit.elim _ _
  · intro n _ x
    have hU : Subsingleton (π_ n Unit ()) := by
      refine ⟨fun p q => ?_⟩
      refine Quotient.inductionOn₂ p q fun f g => ?_
      have hfg : f = g := GenLoop.ext _ _ fun _ => Subsingleton.elim _ _
      subst hfg
      rfl
    refine ⟨fun a b _ => (hn n x).elim a b, fun y => ?_⟩
    exact ⟨⟦GenLoop.const⟧, hU.elim _ _⟩

private lemma sameWeakType_convex_real {S : Set ℝ} (hne : S.Nonempty) (hconv : Convex ℝ S) :
    sameWeakType (TopCat.of S) (TopCat.of Unit) := by
  apply weakComparison_unit_of_subsingleton hne.to_subtype
  · refine ⟨fun p q => ?_⟩
    refine Quotient.inductionOn₂ p q fun a b => ?_
    apply ZerothHomotopy.sound
    exact
      ({ toFun := fun t : unitInterval =>
          ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ),
            hconv a.2 b.2 (sub_nonneg.mpr t.2.2) t.2.1 (by ring)⟩
         continuous_toFun := by fun_prop
         source' := by apply Subtype.ext; simp
         target' := by apply Subtype.ext; simp } : Path a b)
  · intro n x
    refine ⟨fun p q => ?_⟩
    refine Quotient.inductionOn₂ p q fun f g => ?_
    have hnull : ∀ h : Ω^ (Fin n) S x, GenLoop.Homotopic h GenLoop.const := by
      intro h
      exact Nonempty.intro
        { toFun := fun p : unitInterval × (Fin n → unitInterval) =>
            ⟨(1 - (p.1 : ℝ)) * (h p.2 : ℝ) + (p.1 : ℝ) * (x : ℝ),
              hconv (h p.2).2 x.2 (sub_nonneg.mpr p.1.2.2) p.1.2.1 (by ring)⟩
          continuous_toFun := by fun_prop
          map_zero_left := fun y => by apply Subtype.ext; simp
          map_one_left := fun y => by apply Subtype.ext; simp [GenLoop.const]
          prop' := fun t y hy => by
            apply Subtype.ext
            have hby : (h y : ℝ) = (x : ℝ) := congrArg Subtype.val (GenLoop.boundary h y hy)
            simp [hby]
            ring }
    exact Quotient.sound ((hnull f).trans (hnull g).symm)

private lemma locallyWeaklyContractible_real : locallyWeaklyContractible ℝ := by
  intro y V hV hy
  rcases Metric.isOpen_iff.mp hV y hy with ⟨ε, hε, hball⟩
  refine ⟨Metric.ball y ε, Metric.isOpen_ball, Metric.mem_ball_self hε, hball, ?_⟩
  exact sameWeakType_convex_real ⟨y, Metric.mem_ball_self hε⟩ (convex_ball y ε)

private abbrev I01 : Type := Set.Icc (0 : ℝ) 1

private lemma locallyWeaklyContractible_I01 : locallyWeaklyContractible I01 := by
  intro x V hV hx
  rcases Metric.isOpen_iff.mp hV x hx with ⟨ε, hε, hball⟩
  let U : Set I01 := Metric.ball x ε
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hxU : x ∈ U := Metric.mem_ball_self hε
  have hconv_I01 : Convex ℝ (Set.Icc (0 : ℝ) 1) := convex_Icc 0 1
  have hconv_ball : Convex ℝ (Metric.ball (x : ℝ) ε) := convex_ball (x : ℝ) ε
  have hcomb : ∀ (a b : U) (s t : ℝ), 0 ≤ s → 0 ≤ t → s + t = 1 →
      s * a.1.1 + t * b.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧
      s * a.1.1 + t * b.1.1 ∈ Metric.ball (x : ℝ) ε := by
    intro a b s t hs ht hst
    exact ⟨hconv_I01 a.1.2 b.1.2 hs ht hst, hconv_ball a.2 b.2 hs ht hst⟩
  refine ⟨U, hUopen, hxU, hball, ?_⟩
  apply weakComparison_unit_of_subsingleton ⟨⟨x, hxU⟩⟩
  · refine ⟨fun p q => ?_⟩
    refine Quotient.inductionOn₂ p q fun a b => ?_
    apply ZerothHomotopy.sound
    exact
      ({ toFun := fun t : unitInterval =>
          ⟨⟨(1 - (t : ℝ)) * a.1.1 + (t : ℝ) * b.1.1,
              (hcomb a b (1 - (t : ℝ)) (t : ℝ) (sub_nonneg.mpr t.2.2) t.2.1 (by ring)).1⟩,
            (hcomb a b (1 - (t : ℝ)) (t : ℝ) (sub_nonneg.mpr t.2.2) t.2.1 (by ring)).2⟩
         continuous_toFun := by fun_prop
         source' := by apply Subtype.ext; apply Subtype.ext; simp
         target' := by apply Subtype.ext; apply Subtype.ext; simp } : Path a b)
  · intro n u
    refine ⟨fun p q => ?_⟩
    refine Quotient.inductionOn₂ p q fun f g => ?_
    have hnull : ∀ h : Ω^ (Fin n) U u, GenLoop.Homotopic h GenLoop.const := by
      intro h
      exact Nonempty.intro
        { toFun := fun p : unitInterval × (Fin n → unitInterval) =>
            ⟨⟨(1 - (p.1 : ℝ)) * (h p.2).1.1 + (p.1 : ℝ) * u.1.1,
                (hcomb (h p.2) u (1 - (p.1 : ℝ)) (p.1 : ℝ)
                  (sub_nonneg.mpr p.1.2.2) p.1.2.1 (by ring)).1⟩,
              (hcomb (h p.2) u (1 - (p.1 : ℝ)) (p.1 : ℝ)
                (sub_nonneg.mpr p.1.2.2) p.1.2.1 (by ring)).2⟩
          continuous_toFun := by fun_prop
          map_zero_left := fun y => by apply Subtype.ext; apply Subtype.ext; simp
          map_one_left := fun y => by apply Subtype.ext; apply Subtype.ext; simp [GenLoop.const]
          prop' := fun t y hy => by
            apply Subtype.ext
            apply Subtype.ext
            have hby : (h y).1.1 = u.1.1 :=
              congrArg (fun z : U => z.1.1) (GenLoop.boundary h y hy)
            simp [hby]
            ring }
    exact Quotient.sound ((hnull f).trans (hnull g).symm)

private noncomputable def fReal (t : ℝ) : ℝ := t * (Real.sin (1 / t) ^ 2 + t)

private lemma continuous_fReal : Continuous fReal := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (ε / 2) 1, lt_min (half_pos hε) zero_lt_one, fun x hx => ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    rw [Real.dist_eq]
    unfold fReal
    simp only [zero_mul, sub_zero]
    have hx1 : |x| < 1 := lt_of_lt_of_le hx (min_le_right _ _)
    have hx2 : |x| < ε / 2 := lt_of_lt_of_le hx (min_le_left _ _)
    have hsin : |Real.sin (1 / x) ^ 2 + x| ≤ 2 := by
      have h1 : Real.sin (1 / x) ^ 2 ≤ 1 := Real.sin_sq_le_one (1 / x)
      have h0 : 0 ≤ Real.sin (1 / x) ^ 2 := sq_nonneg _
      have hxa : -1 ≤ x ∧ x ≤ 1 := abs_le.mp (le_of_lt hx1)
      rw [abs_le]
      constructor <;> linarith
    rw [abs_mul]
    calc
      |x| * |Real.sin (1 / x) ^ 2 + x| ≤ |x| * 2 :=
        mul_le_mul_of_nonneg_left hsin (abs_nonneg x)
      _ < ε := by linarith
  · unfold fReal
    exact continuousAt_id.mul
      (((Real.continuous_sin.continuousAt.comp
        (continuousAt_const.div continuousAt_id ht)).pow 2).add continuousAt_id)

private noncomputable def fMap (x : I01) : ℝ := fReal x.1

private lemma continuous_fMap : Continuous fMap :=
  continuous_fReal.comp continuous_subtype_val

private lemma isProperMap_fMap : IsProperMap fMap :=
  continuous_fMap.isProperMap

private lemma preimage_zero_subsingleton : Subsingleton (fMap ⁻¹' ({0} : Set ℝ) : Set I01) := by
  refine ⟨fun a b => ?_⟩
  have hzero : ∀ u : (fMap ⁻¹' ({0} : Set ℝ) : Set I01), u.1.1 = 0 := by
    intro u
    have hu : fReal u.1.1 = 0 := u.2
    have hge0 : 0 ≤ u.1.1 := u.1.2.1
    by_contra hne
    have hpos : 0 < u.1.1 := lt_of_le_of_ne hge0 (Ne.symm hne)
    have hsin : 0 ≤ Real.sin (1 / u.1.1) ^ 2 := sq_nonneg _
    have hgt : 0 < fReal u.1.1 := mul_pos hpos (by linarith)
    linarith
  apply Subtype.ext
  apply Subtype.ext
  rw [hzero a, hzero b]

private lemma not_subsingleton_zeroth_preimage {U : Set ℝ}
    (hU : IsOpen U) (h0U : (0 : ℝ) ∈ U) (hUV : U ⊆ Set.Ioo (-1 / 100 : ℝ) (1 / 100)) :
    ¬ Subsingleton (ZerothHomotopy (fMap ⁻¹' U : Set I01)) := by
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ Set.Ico 0 t ⊆ U}
  have hS_ne : S.Nonempty := ⟨0, le_rfl, by simp⟩
  have hS_bdd : BddAbove S := by
    refine ⟨1 / 100, fun t ht => ?_⟩
    by_contra hgt
    push Not at hgt
    have hmem : (1 / 100 : ℝ) ∈ U := ht.2 ⟨by norm_num, hgt⟩
    have := (hUV hmem).2
    linarith
  let r : ℝ := sSup S
  have hr_pos : 0 < r := by
    rcases Metric.isOpen_iff.mp hU 0 h0U with ⟨δ, hδ, hball⟩
    have hδS : δ ∈ S := by
      refine ⟨le_of_lt hδ, fun a ha => hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ha.1]
      exact ha.2
    exact lt_of_lt_of_le hδ (le_csSup hS_bdd hδS)
  have hr_le : r ≤ 1 / 100 := csSup_le hS_ne fun t ht => by
    by_contra hgt
    push Not at hgt
    have := (hUV (ht.2 ⟨by norm_num, hgt⟩)).2
    linarith
  have hIco_sub : Set.Ico 0 r ⊆ U := by
    intro a ha
    rcases (lt_csSup_iff hS_bdd hS_ne).mp ha.2 with ⟨t, htS, hat⟩
    exact htS.2 ⟨ha.1, hat⟩
  have hr_not_mem : r ∉ U := by
    intro hrU
    rcases Metric.isOpen_iff.mp hU r hrU with ⟨η, hη, hball⟩
    have hηS : r + η ∈ S := by
      refine ⟨by linarith, fun a ha => ?_⟩
      by_cases har : a < r
      · exact hIco_sub ⟨ha.1, har⟩
      · push Not at har
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith [ha.2]
    have := le_csSup hS_bdd hηS
    linarith
  let k : ℕ := Nat.floor (1 / (Real.pi * Real.sqrt r)) + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  let xk : ℝ := 1 / ((k : ℝ) * Real.pi)
  let yk : ℝ := 1 / (((k : ℝ) + 1 / 2) * Real.pi)
  have hxk_pos : 0 < xk := by positivity
  have hyk_pos : 0 < yk := by positivity
  have hyk_lt_xk : yk < xk := by
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith
  have hxk_le1 : xk ≤ 1 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_pos _)
    have hpi1 : 1 ≤ Real.pi := le_of_lt (lt_trans (by norm_num : (1 : ℝ) < 3) Real.pi_gt_three)
    have : 1 ≤ (k : ℝ) * Real.pi := by nlinarith
    exact (div_le_one (by positivity)).mpr this
  have hfxk_eq : fReal xk = xk ^ 2 := by
    unfold fReal
    have h1 : 1 / xk = (k : ℝ) * Real.pi := by
      dsimp only [xk]
      rw [one_div_one_div]
    rw [h1, Real.sin_nat_mul_pi]
    ring
  have hfxk_lt_r : fReal xk < r := by
    rw [hfxk_eq]
    have hk_gt : 1 / (Real.pi * Real.sqrt r) < (k : ℝ) := by
      dsimp only [k]
      push_cast
      exact Nat.lt_floor_add_one (1 / (Real.pi * Real.sqrt r))
    have hxk_lt_sqrt : xk < Real.sqrt r := by
      dsimp only [xk]
      rw [div_lt_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ (by positivity)).mp hk_gt
      linarith
    have hsq : xk ^ 2 < (Real.sqrt r) ^ 2 :=
      pow_lt_pow_left₀ hxk_lt_sqrt (le_of_lt hxk_pos) (by norm_num)
    rwa [Real.sq_sqrt (le_of_lt hr_pos)] at hsq
  have hfyk_gt_r : r < fReal yk := by
    have h1 : 1 / yk = (k : ℝ) * Real.pi + Real.pi / 2 := by
      dsimp only [yk]
      rw [one_div_one_div]
      ring
    have hsin1 : Real.sin (1 / yk) ^ 2 = 1 := by
      rw [h1, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, ← pow_mul, mul_comm, pow_mul]
      norm_num
    have hfyk_gt_yk : yk < fReal yk := by
      unfold fReal
      rw [hsin1]
      nlinarith
    have hk_le : (k : ℝ) ≤ 1 / (Real.pi * Real.sqrt r) + 1 := by
      dsimp only [k]
      push_cast
      have hnn : 0 ≤ 1 / (Real.pi * Real.sqrt r) := by positivity
      linarith [Nat.floor_le hnn]
    have hsqrt_le : Real.sqrt r ≤ 1 / 10 := by
      have : Real.sqrt r ≤ Real.sqrt (1 / 100) := Real.sqrt_le_sqrt hr_le
      have h100 : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
        norm_num
      linarith
    have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
    have hdenom : (((k : ℝ) + 1 / 2) * Real.pi) * r < 1 := by
      have hstep1 : ((k : ℝ) + 1 / 2) * Real.pi ≤ 1 / Real.sqrt r + (3 / 2) * Real.pi := by
        have hmul : (1 / (Real.pi * Real.sqrt r)) * Real.pi = 1 / Real.sqrt r := by
          field_simp
        nlinarith
      have hstep2 : (1 / Real.sqrt r + (3 / 2) * Real.pi) * r =
          Real.sqrt r + (3 / 2) * Real.pi * r := by
        have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt (le_of_lt hr_pos)
        have hne : Real.sqrt r ≠ 0 := ne_of_gt hsqrt_pos
        field_simp
        nlinarith
      have hstep3 : Real.sqrt r + (3 / 2) * Real.pi * r < 1 := by nlinarith
      nlinarith
    have hryk : r < yk := by
      dsimp only [yk]
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith
  have hr_mem_Icc : r ∈ Set.Icc (fReal xk) (fReal yk) := ⟨le_of_lt hfxk_lt_r, le_of_lt hfyk_gt_r⟩
  rcases intermediate_value_Icc' (le_of_lt hyk_lt_xk) continuous_fReal.continuousOn hr_mem_Icc with
    ⟨z, hzIcc, hfz⟩
  have hz_pos : 0 < z := lt_of_lt_of_le hyk_pos hzIcc.1
  have hz_lt_xk : z < xk := by
    refine lt_of_le_of_ne hzIcc.2 ?_
    intro hzx
    subst hzx
    linarith
  let p0 : (fMap ⁻¹' U : Set I01) := ⟨⟨0, le_rfl, zero_le_one⟩, by
    change fReal 0 ∈ U
    simpa [fReal] using h0U⟩
  let px : (fMap ⁻¹' U : Set I01) := ⟨⟨xk, le_of_lt hxk_pos, hxk_le1⟩, by
    change fReal xk ∈ U
    exact hIco_sub ⟨by rw [hfxk_eq]; positivity, hfxk_lt_r⟩⟩
  intro hsub
  have heq : ZerothHomotopy.mk p0 = ZerothHomotopy.mk px := hsub.elim _ _
  have hjoined : Joined p0 px := Quotient.exact heq
  rcases hjoined with ⟨γ⟩
  let g : ℝ → ℝ := fun t => (γ (Set.projIcc 0 1 zero_le_one t)).1.1
  have hg_cont : Continuous g :=
    continuous_subtype_val.comp (continuous_subtype_val.comp
      (γ.continuous.comp continuous_projIcc))
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := by
      apply Subtype.ext; simp [Set.projIcc]
    rw [hproj, γ.source]
  have hg1 : g 1 = xk := by
    dsimp only [g]
    have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := by
      apply Subtype.ext; simp [Set.projIcc]
    rw [hproj, γ.target]
  have hz_in : z ∈ Set.Icc (g 0) (g 1) := by rw [hg0, hg1]; exact ⟨le_of_lt hz_pos, le_of_lt hz_lt_xk⟩
  rcases intermediate_value_Icc zero_le_one hg_cont.continuousOn hz_in with ⟨t, _, hgt⟩
  have hproj_val : (γ (Set.projIcc 0 1 zero_le_one t)).1.1 = z := hgt
  have hmemU : fReal (γ (Set.projIcc 0 1 zero_le_one t)).1.1 ∈ U :=
    (γ (Set.projIcc 0 1 zero_le_one t)).2
  rw [hproj_val, hfz] at hmemU
  exact hr_not_mem hmemU

end MO447546Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447546.main) := by
  intro hmain
  have hspec := hmain MO447546Proof.I01 ℝ
    MO447546Proof.locallyWeaklyContractible_I01
    MO447546Proof.locallyWeaklyContractible_real
    MO447546Proof.fMap
    MO447546Proof.isProperMap_fMap
    0 (Set.Ioo (-1 / 100 : ℝ) (1 / 100)) isOpen_Ioo (by norm_num)
  rcases hspec with ⟨U, hUopen, h0U, hUV, hweak⟩
  have hsub0 : Subsingleton (ZerothHomotopy (MO447546Proof.fMap ⁻¹' ({0} : Set ℝ) : Set MO447546Proof.I01)) := by
    have := MO447546Proof.preimage_zero_subsingleton
    refine ⟨fun a b => ?_⟩
    refine Quotient.inductionOn₂ a b fun x y => ?_
    have : x = y := Subsingleton.elim x y
    subst this
    rfl
  have hsubU : Subsingleton (ZerothHomotopy (MO447546Proof.fMap ⁻¹' U : Set MO447546Proof.I01)) :=
    (MO447546Proof.subsingleton_zeroth_of_sameWeakType hweak).mpr hsub0
  exact MO447546Proof.not_subsingleton_zeroth_preimage hUopen h0U hUV hsubU
