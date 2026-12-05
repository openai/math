module

public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

namespace OAI

@[expose] public section
/-!
Radial compression with support control. This is one input to Brown engulfing.
-/
noncomputable section
namespace AlgebraicTopology.OpenCell
open Filter Set Function Topology
section Tent
variable (a b c d : ℝ) -- 0 < a < b ≤ c < d. send c to b
-- As continuous max/min positive slopes: slope at outer segment > 1, inner < 1, then 1 again
def tent (x : ℝ) : ℝ := min x (max (a + (b-a)/(c-a)*(x-a)) (d + (d-b)/(d-c)*(x-d)))
variable {a b c d} (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
include hab hbc hcd
theorem tent_mono : StrictMono (tent a b c d) := by
  intro x y hxy
  apply lt_min
  · exact lt_of_le_of_lt (min_le_left _ _) hxy
  refine lt_of_le_of_lt (min_le_right _ _) ?_
  have h₁ : 0 < (b-a)/(c-a) := div_pos (sub_pos.mpr hab) (sub_pos.mpr (lt_of_lt_of_le hab hbc))
  have h₂ : 0 < (d-b)/(d-c) := div_pos (sub_pos.mpr (lt_of_le_of_lt hbc hcd)) (sub_pos.mpr hcd)
  apply max_lt
  · exact lt_of_lt_of_le (show a+_ < a+(b-a)/(c-a)*(y-a) by gcongr) (le_max_left _ _)
  · exact lt_of_lt_of_le (show d+_ < d+(d-b)/(d-c)*(y-d) by gcongr) (le_max_right _ _)

omit hcd in
theorem tent_lo {x : ℝ} (hx : x ≤ a) : tent a b c d x = x := by
  have hac := lt_of_lt_of_le hab hbc
  have h : (b-a)/(c-a) ≤ 1 := (div_le_one (sub_pos.mpr hac)).2 (by linarith)
  apply min_eq_left
  apply le_trans _ (le_max_left _ _)
  nlinarith

omit hab in
theorem tent_hi {x : ℝ} (hx : d ≤ x) : tent a b c d x = x := by
  have h : 1 ≤ (d-b)/(d-c) := (one_le_div (sub_pos.mpr hcd)).2 (by linarith)
  apply min_eq_left
  apply le_trans _ (le_max_right _ _)
  nlinarith
theorem tent_at : tent a b c d c = b := by
  have ha : c - a ≠ 0 := (sub_pos.mpr (lt_of_lt_of_le hab hbc)).ne'
  have hd : d - c ≠ 0 := (sub_pos.mpr hcd).ne'
  have h : c - d = -(d-c) := neg_sub .. |>.symm -- ?
  rw [tent, h, mul_neg, div_mul_cancel₀ _ hd, div_mul_cancel₀ _ ha,
    ← sub_eq_add_neg, sub_sub_cancel, add_sub_cancel, max_self, min_eq_right hbc]
theorem tent_surj : Surjective (tent a b c d) := by
  apply Continuous.surjective (f := tent a b c d)
  · unfold tent; fun_prop
  · apply tendsto_id.congr'
    filter_upwards [eventually_ge_atTop d] with x hx using (tent_hi hbc hcd hx).symm
  · apply tendsto_id.congr'
    filter_upwards [eventually_le_atBot a] with x hx using (tent_lo hab hbc hx).symm
noncomputable def tentIso :=
    StrictMono.orderIsoOfSurjective (tent a b c d) (tent_mono hab hbc hcd) (tent_surj hab hbc hcd)
lemma tent_apply (x : ℝ) : (tentIso hab hbc hcd) x = tent a b c d x := rfl
end Tent
section Rad
variable {f : ℝ ≃o ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def radialMap (f : ℝ ≃o ℝ) (x : E) := (f ‖x‖ / ‖x‖) • x
variable (h : f 0 = 0)
include h
lemma norm_radialMap (x : E) : ‖radialMap f x‖ = f ‖x‖ := by
  rcases eq_or_ne x 0 with rfl|hx
  · simp [radialMap, h]
  rw [radialMap, norm_smul, Real.norm_eq_abs, abs_of_nonneg, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]
  exact div_nonneg (h ▸ f.monotone (norm_nonneg x)) (norm_nonneg _)
theorem radialMap_symm : LeftInverse (radialMap f.symm : E → E) (radialMap f) := by
  intro x
  rcases eq_or_ne x 0 with rfl|hx
  · simp [radialMap]
  have hx₀ := norm_pos_iff.mpr hx
  have h₁ : 0 < f ‖x‖ := h ▸ f.strictMono hx₀
  rw [radialMap, norm_radialMap h, OrderIso.symm_apply_apply, radialMap, smul_smul]
  rw [show _ / _ * _ = (1 : ℝ) by field_simp, one_smul]

omit h in
lemma radialMap_inside {a : ℝ} (ha : ∀ x ≤ a, f x = x) {x : E} (hx : ‖x‖ ≤ a) :
    radialMap f x = x := by
  rcases eq_or_ne x 0 with rfl|hx'
  · simp [radialMap]
  · rw [radialMap, ha _ hx, div_self (norm_ne_zero_iff.mpr hx'), one_smul]
omit h in
theorem radialMap_cont {a : ℝ} (ha : 0 < a) (hf : ∀ x ≤ a, f x = x) :
    Continuous (radialMap (E := E) f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases eq_or_ne x 0 with rfl|hx
  · apply (continuousAt_id (x := (0 : E))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : E) ha] with y hy
    apply radialMap_inside hf; simp at hy; exact hy.le
  · unfold radialMap
    fun_prop (disch := simp_all)
end Rad

/-- Compress the `R`-ball into the `r`-ball, stationary inside `a` and outside `d`.
This is used twice: first to prepare a compact subset in one chart, then to engulf in a larger
chart. No differentiability claimed. -/
theorem exists_radial_compress (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a r R d : ℝ} (ha : 0 < a) (har : a < r) (hrR : r ≤ R) (hRd : R < d) :
    ∃ H : E ≃ₜ E, (∀ x : E, ‖x‖ ≤ a → H x = x) ∧
      (∀ x : E, d ≤ ‖x‖ → H x = x) ∧
        MapsTo H (Metric.closedBall 0 R) (Metric.closedBall 0 r) := by
  let f := tentIso har hrR hRd
  have hlo : ∀ x ≤ a, f x = x := fun _ hx => tent_lo har hrR hx
  have hsym : ∀ x ≤ a, f.symm x = x := fun x hx => f.symm_apply_eq.mpr (hlo x hx).symm -- check
  let F : E ≃ₜ E := {
    toFun := radialMap f
    invFun := radialMap f.symm
    left_inv := radialMap_symm (hlo 0 ha.le)
    right_inv := radialMap_symm (hsym 0 ha.le)
    continuous_toFun := radialMap_cont ha hlo
    continuous_invFun := radialMap_cont ha hsym }
  refine ⟨F, fun x hx => radialMap_inside hlo hx, ?_, ?_⟩
  · intro x hx
    change radialMap f x = x
    have hnx := lt_of_le_of_lt' hx (lt_trans ha (lt_trans (lt_of_lt_of_le har hrR) hRd)) -- check
    rw [radialMap, show f ‖x‖ = ‖x‖ from tent_hi hrR hRd hx, div_self hnx.ne', one_smul]
  · intro x hx
    simp at hx ⊢
    change ‖radialMap f x‖ ≤ r
    rw [norm_radialMap (hlo 0 ha.le)]
    exact le_trans (f.monotone hx) (le_of_eq (tent_at har hrR hRd))
end AlgebraicTopology.OpenCell

end

end

end OAI
