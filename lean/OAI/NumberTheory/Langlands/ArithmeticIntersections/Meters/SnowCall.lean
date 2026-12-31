module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Lantern
public import OAI.Geometry.Langlands.RelativeDisplacement

/-!
# Snow movements and the call function
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Probability.Langlands

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

lemma integrable_snow (v : ℝ≥0) : Integrable (fun x => x) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal' 2 (by simp)).integrable (by norm_num)

lemma continuous_snow_call (s : ℝ) :
    Continuous (fun a : ℝ => callPayoff (gaussianReal 0 (a^2).toNNReal) s) := by
  let μ := gaussianReal 0 1
  have eqn (a : ℝ) : callPayoff (gaussianReal 0 (a^2).toNNReal) s =
      ∫ x, max (a*x - s) 0 ∂μ := by
    have g : Measure.map (a * ·) μ = gaussianReal 0 (a^2).toNNReal := by
      rw [gaussianReal_map_const_mul, mul_zero,mul_one]
      congr 1
      exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _)).symm
    rw [←g,callPayoff,integral_map (by fun_prop) (by fun_prop)]
  simp_rw [eqn]
  rw [continuous_iff_continuousAt]
  intro a
  obtain ⟨b,hb⟩ := exists_gt |a|
  refine continuousAt_of_dominated (bound := fun x => b*|x| + |s|)
    (.of_forall fun _ => by fun_prop) ?_
    (((integrable_snow 1).abs.const_mul _).add (integrable_const _))
    (.of_forall fun _ => by fun_prop)
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hb)] with c hc
  refine .of_forall fun x => ?_
  rw [Real.norm_of_nonneg (le_max_right ..)]
  have : 0 ≤ b := (abs_nonneg _).trans hb.le
  apply max_le _ (by positivity)
  rw [sub_eq_add_neg]
  apply add_le_add
  · exact (le_abs_self _).trans <| by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (le_of_lt hc) (abs_nonneg x)
  · exact neg_le_abs s

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
