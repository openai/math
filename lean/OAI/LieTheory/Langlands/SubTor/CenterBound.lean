module

public import OAI.LieTheory.Langlands.RootAPI
public import OAI.NumberTheory.Langlands.LieAlg.IdealGroup

/-!
# A bound on the center

In a centerless-Lie-algebra compact connected group, the center has order
at most `3^dim`. Indeed a norm-minimizing torus log of a central element
pairs with every root in `{-2π,0,2π}`, which determines it on a linearly
independent family.
-/

public section

namespace OAI.LieTheory.Langlands.SubTor

open NumberTheory.Langlands

open scoped RealInnerProductSpace Real
open Function

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [RootGeometry.{u}] {T : SubTor G}


lemma exists_alcove_log (hT : T.IsMax) (t : T.S) :
    ∃ y, T.exp ((2 * π) • y) = t ∧ ∀ a ∈ T.roots, |⟪a, y⟫| ≤ 1 := by
  let s := {y | T.exp ((2 * π) • y) = t}
  have hc : IsClosed s := isClosed_eq (T.continuous_exp.comp
    (continuous_id.const_smul (2 * π))) continuous_const
  have hne : s.Nonempty := by
    obtain ⟨x, hx⟩ := T.exp_surjective t
    exact ⟨(2 * π)⁻¹ • x, show T.exp _ = t by rw [smul_inv_smul₀ (by positivity), hx]⟩
  obtain ⟨y, hy, he⟩ := hc.exists_infDist_eq_dist hne 0
  change T.exp _ = t at hy
  have le (a : T.h) (ha : a ∈ T.roots) : ⟪a, y⟫ ≤ 1 := by
    have hy' : y + -(T.coroot a) ∈ s := by
      change T.exp _ = t
      rw [smul_add, smul_neg, T.exp_add, hy, T.exp_neg,
        T.mem_Y.mp (hT.coroot_mem_Y ha), inv_one, mul_one]
    have n : ‖y‖ ≤ ‖y + -(T.coroot a)‖ := by
      simpa only [dist_zero_left] using
        he.symm.le.trans (Metric.infDist_le_dist_of_mem (x := (0:T.h)) hy')
    have n' := pow_le_pow_left₀ (norm_nonneg _) n 2
    have p : 0 < ⟪a, a⟫ := real_inner_self_pos.mpr (T.mem_roots.mp ha).1
    let c := 2 / ⟪a, a⟫
    have e : ⟪T.coroot a,T.coroot a⟫ = c * 2 := by
      rw [coroot, real_inner_smul_left, real_inner_smul_right,
        div_mul_cancel₀ _ p.ne']
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_add_left,
      inner_add_right, inner_add_right, inner_neg_right, inner_neg_left, inner_neg_left,
      inner_neg_right, e, ← real_inner_comm y (T.coroot a), coroot, real_inner_smul_left] at n'
    apply le_of_mul_le_mul_left _ (show 0 < c by unfold c; positivity)
    linarith
  refine ⟨y, hy, fun a ha => abs_le.mpr ⟨?_, le a ha⟩⟩
  have h := le (-a) (T.neg_mem_roots.mpr ha)
  rw [inner_neg_left] at h
  linarith

variable [ConnectedSpace G]

lemma Chamber.ext_of_simple (C : T.Chamber) (hT : T.IsMax) (h : LieAlg.NoCentralLie G)
    {y y' : T.h} (hy : ∀ a ∈ C.simple, ⟪a, y⟫ = ⟪a, y'⟫) : y = y' := by
  have pos (a : T.h) (ha : a ∈ C.pos) : ⟪a, y⟫ = ⟪a, y'⟫ := by
    have hx : a ∈ AddSubmonoid.closure (C.simple : Set T.h) := by
      rw [C.closure_simple]; exact AddSubmonoid.subset_closure ha
    clear ha
    induction hx using AddSubmonoid.closure_induction with
    | mem b hb => exact hy b hb
    | zero => simp
    | add _ _ _ _ ha hb => rw [inner_add_left, inner_add_left, ha, hb]
  refine sub_eq_zero.mp (Subtype.ext (h (y - y').val (fun t => ?_)))
  change LieAlg.exp (t • (y - y')).val ∈ _
  rw [← T.coe_exp, hT.mem_center_iff]
  intro a ha
  have he : ⟪a, y⟫ = ⟪a, y'⟫ := by
    rcases C.pos_or_neg ha with h | h
    · exact pos a h
    · simpa using pos _ h
  rw [T.char_exp (T.root_mem_X ha), real_inner_smul_right, inner_sub_right,
    he, sub_self, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

lemma center_bound (h : LieAlg.NoCentralLie G) :
    Finite (Subgroup.center G) ∧
      Nat.card (Subgroup.center G) ≤ 3 ^ Module.finrank ℝ (LieAlg G) := by
  classical
  obtain ⟨T, hT⟩ := exists_isMax G
  obtain ⟨C⟩ := T.exists_chamber
  have le : Subgroup.center G ≤ T.S :=
    hT.centralizer_eq ▸ Subgroup.center_le_centralizer _
  choose y hy hb using (fun g : Subgroup.center G =>
    exists_alcove_log hT ⟨g, le g.property⟩)
  let S := Finset.Icc (-1 : ℤ) 1
  have int (g) (a : C.simple) : ∃ n : S, ⟪a.val, y g⟫ = n.val := by
    have cen : (T.exp ((2 * π) • y g)).val ∈ Subgroup.center G := by
      rw [hy]; exact g.property
    have ha := C.pos_subset (C.simple_subset a.property)
    have one := (hT.mem_center_iff _).mp cen _ ha
    rw [T.char_exp (T.root_mem_X ha), real_inner_smul_right, Complex.exp_eq_one_iff] at one
    obtain ⟨n, hn⟩ := one
    have eq : ⟪a.val, y g⟫ = n := by
      apply mul_left_cancel₀ (show 2 * π ≠ 0 by positivity)
      rw [mul_comm (2 * π) (n : ℝ)]
      rw [← mul_assoc] at hn
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hn
    refine ⟨⟨n, Finset.mem_Icc.mpr ?_⟩, eq⟩
    have e := hb g _ ha
    rw [eq] at e
    exact_mod_cast abs_le.mp e
  choose f hf using int
  have hi : Injective f := by
    intro g g' e
    have e' : y g = y g' := by
      apply C.ext_of_simple hT h
      intro a ha
      exact (hf g ⟨a, ha⟩).trans (by rw [e]; exact (hf g' ⟨a, ha⟩).symm)
    apply Subtype.ext
    exact congrArg (fun t : T.S => t.val)
      ((hy g).symm.trans ((congrArg (fun u => T.exp ((2 * π) • u)) e').trans (hy g')))
  refine ⟨Finite.of_injective f hi, (Nat.card_le_card_of_injective f hi).trans ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe,
    show S.card = 3 by decide]
  exact Nat.pow_le_pow_right (by decide)
    ((C.li_simple hT).fintype_card_le_finrank.trans T.h.finrank_le)

end OAI.LieTheory.Langlands.SubTor
