module
public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Continuous averaging of a phase
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open Complex Filter
open scoped Topology

theorem tendsto_avg_exp (w : ℝ) :
    Tendsto (fun b : ℝ => b⁻¹ • ∫ t in (0:ℝ)..b, exp (I*w*t)) atTop
      (𝓝 (if w = 0 then 1 else 0)) := by
  split
  next h =>
    subst w
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with b hb
    simp [hb.ne']
  next h =>
    have hne : I * (w:ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr h)
    refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.mul_const
      ((1+1)/‖I*(w:ℂ)‖) |>.trans_eq (by simp))
    filter_upwards [eventually_gt_atTop 0] with b hb
    rw [integral_exp_mul_complex hne, norm_smul, norm_div, ofReal_zero, mul_zero, exp_zero,
      norm_inv, Real.norm_of_nonneg hb.le]
    gcongr
    exact (norm_sub_le ..).trans (by simp [norm_exp])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
