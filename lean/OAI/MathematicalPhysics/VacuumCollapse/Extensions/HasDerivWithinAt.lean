module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Trace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-! # Determinant derivatives for the emitter phase-volume calculation -/

namespace OAI.MathematicalPhysics.VacuumCollapse.Extensions.HasDerivWithinAt

set_option autoImplicit false
public section
open Extensions
open _root_.Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ} {s : Set ℝ} {x : ℝ}

/-- Jacobi formula, without invertibility assumption. -/
theorem matrix_det (h : HasDerivWithinAt A A' s x) :
    HasDerivWithinAt (fun t ↦ (A t).det) (A' * (A x).adjugate).trace s x := by
  rw [← SmoothBranching.fderiv_det_apply]
  open scoped Matrix.Norms.Elementwise in
  exact (SmoothBranching.differentiable_det _).hasFDerivAt.comp_hasDerivWithinAt x h

/-- Determinant evolution under left multiplication. -/
theorem det_of_mul {B : Matrix ι ι ℝ}
    (h : HasDerivWithinAt A (B * A x) s x) :
    HasDerivWithinAt (fun t ↦ (A t).det) ((A x).det * B.trace) s x := by
  apply h.matrix_det.congr_deriv
  rw [mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one, trace_smul, smul_eq_mul]

theorem det_of_mul_add_mul {B C : Matrix ι ι ℝ}
    (h : HasDerivWithinAt A (B * A x + A x * C) s x) :
    HasDerivWithinAt (fun t ↦ (A t).det) ((A x).det * (B.trace + C.trace)) s x := by
  apply h.matrix_det.congr_deriv
  rw [add_mul, trace_add, mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one, trace_smul,
    trace_mul_cycle, adjugate_mul, smul_mul, one_mul, trace_smul, smul_eq_mul, smul_eq_mul, mul_add]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Liouville equation for a linear flow. -/
theorem det_of_comp
    {Φ : ℝ → E →L[ℝ] E} {B : E →L[ℝ] E}
    (h : HasDerivWithinAt Φ (B.comp (Φ x)) s x) :
    HasDerivWithinAt (fun t ↦ (Φ t).det) ((Φ x).det * LinearMap.trace ℝ E B) s x := by
  let b := Module.finBasis ℝ E
  let M := LinearMap.toMatrix b b
  open scoped Matrix.Norms.Elementwise in
  have h' := (M.toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivWithinAt x h
  change HasDerivWithinAt (fun t ↦ M (Φ t)) (M (B.toLinearMap.comp (Φ x).toLinearMap)) s x at h'
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  dsimp [M] at h'
  rw [LinearMap.toMatrix_comp b b b] at h'
  simpa only [LinearMap.det_toMatrix] using h'.det_of_mul

end

end OAI.MathematicalPhysics.VacuumCollapse.Extensions.HasDerivWithinAt
