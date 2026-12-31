module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Smooth axial rotations

`rot a t` is rotation through angle `t * rad a` about axis `a`;
defined smoothly also at zero angular velocity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

open scoped Matrix ContDiff
set_option autoImplicit false
noncomputable section

public section
open SmoothBranching

@[expose] def crossCL : V 3 →L[ℝ] V 3 →L[ℝ] V 3 :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp crossProduct)

lemma crossCL_apply (u v : V 3) : crossCL u v = u ⨯₃ v := rfl

/-- Rotation with angular velocity `a` for time `t`. -/
def rot (a : V 3) (t : ℝ) : V 3 →L[ℝ] V 3 :=
  NormedSpace.exp (t • crossCL a)

lemma contDiff_rot (k : ℕ∞ω) :
    ContDiff ℝ k (fun p : V 3 × ℝ => rot p.1 p.2) := by
  apply ContDiff.comp (g := NormedSpace.exp)
  · exact contDiff_iff_contDiffAt.mpr (fun _ => (NormedSpace.exp_analytic _).contDiffAt)
  · exact contDiff_snd.smul (crossCL.contDiff.comp contDiff_fst)

variable (a : V 3) (s t : ℝ)

lemma rot_add (u : V 3) : rot a (s + t) u = rot a s (rot a t u) := by
  unfold rot
  rw [add_smul]
  rw [NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
    (((Commute.refl _).smul_left s).smul_right t)]
  · rfl
  all_goals rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _

lemma rot_smul (u : V 3) : rot (s • a) t u = rot a (s * t) u := by
  rw [mul_comm s]
  simp only [rot, map_smul, mul_smul]

lemma rot_zero (u : V 3) : rot a 0 u = u := by
  simp [rot]

lemma rot_zero_axis (u : V 3) : rot 0 t u = u := by
  simp [rot]

lemma hasDerivAt_rotCL : HasDerivAt (rot a) ((crossCL a).comp (rot a t)) t :=
  hasDerivAt_exp_smul_const' (crossCL a) t

lemma hasDerivAt_rot (u : V 3) :
    HasDerivAt (fun t => rot a t u) (a ⨯₃ rot a t u) t := by
  simpa only [map_zero, add_zero] using!
    (hasDerivAt_rotCL a t).clm_apply (hasDerivAt_const t u)

lemma rot_comm (u : V 3) :
    rot a t (a ⨯₃ u) = a ⨯₃ rot a t u := by
  exact DFunLike.congr_fun
    ((hasDerivAt_exp_smul_const (crossCL a) t).unique (hasDerivAt_rotCL a t)) u

lemma rot_axis : rot a t a = a := by
  rw [is_const_of_deriv_eq_zero (fun s => (hasDerivAt_rot a s a).differentiableAt)
    (fun s => by rw [(hasDerivAt_rot a s a).deriv, ← rot_comm, cross_self, map_zero]) t 0,
    rot_zero]

lemma dot_rot (u v : V 3) : rot a t u ⬝ᵥ rot a t v = u ⬝ᵥ v := by
  let D : V 3 →L[ℝ] V 3 →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ))
  have d (s : ℝ) : HasDerivAt (fun t => rot a t u ⬝ᵥ rot a t v) 0 s := by
    have d := (D.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_rot a s u)).clm_apply
      (hasDerivAt_rot a s v)
    have h (b c : V 3) : 0 = (a ⨯₃ b) ⬝ᵥ c + b ⬝ᵥ (a ⨯₃ c) := by
      rw [dotProduct_comm, ← triple_product_permutation, ← cross_anticomm a c, dotProduct_neg,
        neg_add_cancel]
    rw [h (rot a s u) (rot a s v)]
    exact d
  exact (is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) t 0).trans (by rw [rot_zero, rot_zero])

lemma axis_dot_rot (u : V 3) : a ⬝ᵥ rot a t u = a ⬝ᵥ u := by
  simpa only [rot_axis] using dot_rot a t a u

lemma rad_rot (u : V 3) : rad (rot a t u) = rad u := by
  unfold rad
  rw [dot_rot]

lemma contDiffAt_rot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞ω} {z : E} {A : E → V 3} {T : E → ℝ} {U : E → V 3}
    (ha : ContDiffAt ℝ k A z) (ht : ContDiffAt ℝ k T z) (hu : ContDiffAt ℝ k U z) :
    ContDiffAt ℝ k (fun w => rot (A w) (T w) (U w)) z :=
  ((contDiff_rot k).contDiffAt.comp z (ha.prodMk ht)).clm_apply hu

lemma deriv_rot {s : ℝ} {T : ℝ → ℝ} {U : ℝ → V 3} {t' : ℝ} {u' : V 3}
    (ht : HasDerivAt T t' s) (hu : HasDerivAt U u' s) :
    HasDerivAt (fun w => rot a (T w) (U w))
      (t' • (a ⨯₃ rot a (T s) (U s)) + rot a (T s) u') s :=
  ((hasDerivAt_rotCL a _).scomp s ht).clm_apply hu

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
