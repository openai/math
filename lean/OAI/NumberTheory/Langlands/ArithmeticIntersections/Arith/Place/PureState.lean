module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateSystem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.HomState
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.LMS.DichotomyAPI

/-!
# Extreme states give pure local systems

Use the LMS dichotomy. A split of the complete system would give two
states via the dense raw subsystem, contradicting extremality.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {v : R.Place} {f : R.C → ℝ}

private def post {S T : LMS R.B} (g : v.raw.Hom S) (h : S.Hom T) : v.raw.Hom T where
  toFun x := h (g x)
  map_zero A := by rw [g.map_zero, h.map_zero]
  map_shift x r := by rw [g.map_shift, h.map_shift]
  map_act e x := by rw [g.map_act, h.map_act]
  map_sum k x y := by rw [g.map_sum, h.map_sum]
  map_mul x y := by rw [g.map_mul, h.map_mul]
  map_sup x y := by rw [g.map_sup, h.map_sup]
  map_inf x y := by rw [g.map_inf, h.map_inf]

theorem IsExtremeState.eq_of_value_avg (he : v.IsExtremeState f)
    {g h : R.C → ℝ} (hg : v.IsState g) (hh : v.IsState h)
    (ha : ∀ {A : Row R.B} (x : v.Lat A.bdl),
      stateValue f x = (stateValue g x + stateValue h x)/2) : g = h := by
  have hf : v.IsState f := he.1
  have k : f ∈ openSegment ℝ g h := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext X
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hx : v.IsLocal X
    · obtain ⟨A, x, e⟩ := hx.exists_row_edge
      rw [← hf.value_sub e, ← hg.value_sub e, ← hh.value_sub e,
        stateValue_zero, stateValue_zero, stateValue_zero, ha]
      ring
    · rw [hf.off hx, hg.off hx, hh.off hx]; ring
  exact (he.2 hg hh k).trans (he.2 hh hg (by rwa [openSegment_symm])).symm

variable [LMS.DichotomyAPI.{0}]

theorem StateModel.pure (m : v.StateModel f) (he : v.IsExtremeState f) : m.system.Pure := by
  rcases LMS.DichotomyAPI.dichotomy m.system with h | ⟨⟨d⟩⟩
  · exact h
  obtain ⟨g, hg, eg⟩ := exists_state_of_hom (post m.hom d.f)
  obtain ⟨h, hh, eh⟩ := exists_state_of_hom (post m.hom d.g)
  have eq : g = h := by
    refine he.eq_of_value_avg hg hh ?_
    intro A x
    have e : stateValue f x = A.dim * Ranked.rk (m.hom x.inRaw) := by
      rw [m.value, mul_div_cancel₀ _ A.dim_ne_zero]
    rw [eg, eh, e, d.rk_eq]
    rw [← mul_div_assoc, mul_add]
    rfl
  obtain ⟨A, y, hne⟩ := d.nontrivial
  exfalso
  apply hne
  refine (m.dense A).induction_on y (isClosed_eq
    (BTMetric.continuous_rk.comp (d.continuous_f A))
    (BTMetric.continuous_rk.comp (d.continuous_g A))) ?_
  intro a
  obtain ⟨x, rfl⟩ := Lat.bijective_inRaw.2 a
  exact mul_left_cancel₀ A.dim_ne_zero
    ((eg x).symm.trans (eq.symm ▸ eh x))

theorem Eval.pure [LMS.RevalueAPI.{0}] [EvalExtreme] (e : v.Eval) : e.system.Pure :=
  e.isState.model.pure (EvalExtreme.isExtreme e)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
