module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-! Basic lemmas about real hyperbolic functions, for the Euler calculations. -/

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Hyp

open Real Filter
open scoped Topology

theorem tanh_sq_add_sech_sq (x : ℝ) :
    tanh x ^ 2 + (cosh x)⁻¹ ^ 2 = 1 := by
  rw [tanh_eq_sinh_div_cosh]
  est [cosh_pos x, cosh_sq_sub_sinh_sq x]

theorem hasDerivAt_tanh (x : ℝ) :
    HasDerivAt tanh ((cosh x)⁻¹ ^ 2) x := by
  rw [funext tanh_eq_sinh_div_cosh]
  refine ((hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne').congr_deriv ?_
  rw [← sq, ← sq, cosh_sq_sub_sinh_sq, one_div, inv_pow]

theorem hasDerivAt_sech (x : ℝ) :
    HasDerivAt (fun t => (cosh t)⁻¹) (-(cosh x)⁻¹ * tanh x) x := by
  refine ((hasDerivAt_cosh x).inv (cosh_pos x).ne').congr_deriv ?_
  rw [tanh_eq_sinh_div_cosh]
  est [cosh_pos x]

theorem tendsto_cosh_atTop : Tendsto cosh atTop atTop :=
  tendsto_atTop_mono
    (fun x => show Real.exp x / 2 ≤ cosh x by est [cosh_eq x, Real.exp_pos (-x)])
    (Real.tendsto_exp_atTop.atTop_div_const (by est))

theorem tendsto_cosh_atBot : Tendsto cosh atBot atTop :=
  (tendsto_cosh_atTop.comp tendsto_neg_atBot_atTop).congr cosh_neg

theorem tendsto_tanh_atTop : Tendsto tanh atTop (𝓝 1) := by
  have h := (tendsto_exp_neg_atTop_nhds_zero.div_atTop tendsto_cosh_atTop).const_sub 1
  rw [sub_zero] at h
  refine h.congr fun x => ?_
  rw [tanh_eq_sinh_div_cosh]
  est [cosh_pos x, cosh_sub_sinh x]

theorem tendsto_tanh_atBot : Tendsto tanh atBot (𝓝 (-1)) :=
  (tendsto_tanh_atTop.comp tendsto_neg_atBot_atTop).neg.congr fun x => by
    rw [Function.comp_apply, tanh_neg, neg_neg]

end OAI.MathematicalPhysics.NewtonianGravity.Two.Hyp
