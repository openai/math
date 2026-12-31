module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.OrthogonalTransformations
public import OAI.Analysis.HeatKernel.Definition
public import OAI.Analysis.VectorCalculus.Matrix
import OAI.Analysis.HeatKernel.Kernel

/-!
# Covariance of heat and Stokes kernels

Orthogonal transformations act covariantly (including reflections).
Dilation uses the natural parabolic scaling and the order of each kernel.

Pointwise identities; no need to track integrability in applying these.
-/

open OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
open _root_.MeasureTheory Set

variable (Q : O3) {r t : ℝ}

/-! ## Orthogonal covariance -/

/-- Conjugation action on matrices. -/
def actMat (F : Mat 3 3) : Mat 3 3 := O3.op Q * (F * O3.op Q⁻¹)

theorem actMat_apply (F : Mat 3 3) (x : R3) : actMat Q F x = Q (F (Q⁻¹ x)) := rfl

theorem actMat_outer (u v : R3) :
    actMat Q (outer u v) = outer (Q u) (Q v) := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := Q.surjective x
  simp [actMat_apply, outer_apply, dot_eq_inner]

theorem mtrace_actMat (F : Mat 3 3) : mtrace (actMat Q F) = mtrace F := by
  rw [actMat, mtrace_mul, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

public theorem divg_rotate (u : R3 → R3) (x : R3) :
    coordDivergence (fun y => Q (u (Q⁻¹ y))) x = coordDivergence u (Q⁻¹ x) := by
  change mtrace (fderiv ℝ (Q.toContinuousLinearEquiv ∘ u ∘
    Q.toContinuousLinearEquiv.symm) x) = _
  rw [ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv]
  exact mtrace_actMat Q (fderiv ℝ u (Q⁻¹ x))

theorem dot_rotate (u v : R3) : dot (Q u) v = dot u (Q⁻¹ v) := by
  obtain ⟨w, rfl⟩ := Q.surjective v
  simp [dot_eq_inner]

theorem grad_rotate (f : R3 → ℝ) (x : R3) :
    grad (fun y => f (Q⁻¹ y)) x = Q (grad f (Q⁻¹ x)) := by
  apply ext_inner_right ℝ
  intro v
  rw [← dot_eq_inner, ← dot_eq_inner, dot_rotate, dot_grad_real, dot_grad_real]
  change fderiv ℝ (f ∘ Q.toContinuousLinearEquiv.symm) x v = _
  rw [ContinuousLinearEquiv.comp_right_fderiv]
  rfl

theorem gauss_rotate (t : ℝ) (x : R3) : gaussianKernel t (Q x) = gaussianKernel t x := by
  simp [gaussianKernel]

open Analysis.HeatKernel.KernelOperators hiding act

theorem oseen_rotate (ht : 0 < t) (x : R3) (F : Mat 3 3) :
    oseen t (Q x) (actMat Q F) = Q (oseen t x F) := by
  have hi (y) : KernelOperators.potential t (Q⁻¹ y) = KernelOperators.potential t y := by simp [KernelOperators.potential, gauss_rotate]
  have ht' : 0 < RCLike.re t := ht
  have h (f : R3 → ℝ) (hf : ∀ y, f (Q⁻¹ y) = f y) (y : R3) :
      actMat Q F (grad f y) = Q (F (grad f (Q⁻¹ y))) := by
    have e := grad_rotate Q f y
    rw [funext hf] at e
    rw [e, actMat_apply]
    simp
  rw [KernelOperators.oseen_split ht', KernelOperators.oseen_split ht', h _ (gauss_rotate _ _),
    funext (h _ hi), funext (divg_rotate Q fun y => F (grad (KernelOperators.potential t) y)), grad_rotate]
  simp

/-! ## Parabolic dilation -/

theorem potential_dilate (ht : 0 < t) (hr : 0 < r) (x : R3) :
    KernelOperators.potential (r ^ 2 * t) (r • x) = (r ^ 1)⁻¹ • KernelOperators.potential t x := by
  have h := integral_comp_mul_left_Ioi (fun s => gaussianKernel (r ^ 2 * t + s) (r • x)) 0
    (pow_pos hr 2)
  rw [mul_zero] at h
  apply smul_right_injective ℝ (by positivity : (r ^ 2)⁻¹ ≠ 0)
  refine h.symm.trans ?_
  dsimp only
  rw [smul_smul, ← mul_inv, ← pow_add, KernelOperators.potential, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [← mul_add]
  exact KernelOperators.gaussianKernel_smul (z := t + s) (add_pos ht hs) hr x

theorem coeff_dilate (ht : 0 < t) (hr : 0 < r) (x : R3) (i j k : Fin 3) :
    oseenCoefficient i j k (r ^ 2 * t) (r • x) = (r ^ 4)⁻¹ • oseenCoefficient i j k t x := by
  have ht' : 0 < RCLike.re (r ^ 2 * t) := mul_pos (pow_pos hr 2) ht
  rw [KernelOperators.coeff_formula ht', KernelOperators.coeff_formula (z := t) ht, smul_add]
  refine congrArg₂ (· + ·) ?_ (KernelOperators.iteratedPartialDeriv_scale _ hr (potential_dilate ht hr) _)
  split
  · exact KernelOperators.iteratedPartialDeriv_gaussianKernel_smul (z := t) [k] ht hr x
  · simp

theorem oseen_dilate (ht : 0 < t) (hr : 0 < r) (x : R3) (F : Mat 3 3) :
    oseen (r ^ 2 * t) (r • x) F = (r ^ 4)⁻¹ • oseen t x F := by
  ext i
  simp [KernelOperators.oseen_apply, coeff_dilate ht hr, Finset.mul_sum, mul_assoc]

/-! ## Change of variables -/

open Sim3

lemma integral_cov {f g : R3 → R3} {c : ℝ} (hr : 0 < r)
    (h : ∀ y, f (Q y) = c • Q (r^3 • g (r • y))) :
    (∫ y, f y) = c • Q (∫ y, g y) := by
  rw [← Q.measurePreserving.integral_comp Q.toHomeomorph.measurableEmbedding f,
    integral_rescale hr g]
  simp_rw [h]
  rw [integral_smul]
  exact congrArg _ (Q.toContinuousLinearEquiv.integral_comp_comm _)

lemma act_sub (u : R3 → R3) (x y z : R3) :
    act (r, Q, z) u (x - Q y) = r • Q (u (Q⁻¹ (r • x + z) - r • y)) := by
  simp [act, smul_sub, sub_add_eq_add_sub]

public theorem heat_act {p : Sim3} (ht : 0 ≤ t) (hp : 0 < p.1) (u : R3 → R3) :
    heat t (act p u) = act p (heat (p.1^2 * t) u) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  obtain ⟨r, Q, z⟩ := p
  change 0 < r at hp
  funext x
  rw [heat, ite_eq_right ht.ne', heat, ite_eq_right (show r^2 * t ≠ 0 by positivity), convolution_lsmul]
  conv_rhs => rw [act, convolution_lsmul]
  refine integral_cov Q hp ?_
  intro y
  have e : gaussianKernel (r^2 * t) (r • y) = (r^3)⁻¹ • gaussianKernel t y :=
    KernelOperators.gaussianKernel_smul (z := t) ht hp y
  rw [gauss_rotate, act_sub, e, smul_assoc, smul_inv_smul₀ (by positivity), map_smul, smul_comm]

public theorem stokes_act {p : Sim3} (ht : 0 < t) (hp : 0 < p.1) (u : R3 → R3) :
    stokes t (fun x => outer (act p u x) (act p u x)) =
      p.1^2 • act p (stokes (p.1^2 * t) (fun x => outer (u x) (u x))) := by
  obtain ⟨r, Q, z⟩ := p
  change 0 < r at hp
  have e (v) : outer (r • Q v) (r • Q v) = r^2 • actMat Q (outer v v) := by
    rw [actMat_outer, ← outerCLM_apply, map_smul (outerCLM ℝ), smul_apply, map_smul, smul_smul, sq]
    rfl
  funext x
  conv_rhs => rw [Pi.smul_apply, act, smul_smul]
  refine integral_cov Q hp ?_
  intro y
  dsimp only
  rw [act_sub, e, map_smul, oseen_rotate Q ht, oseen_dilate ht hp,
    smul_smul, map_smul, smul_smul, show r^2 * r * (r^3 * (r^4)⁻¹) = r^2 by field_simp]

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
