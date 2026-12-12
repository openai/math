module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # Fréchet derivatives of matrices

Entrywise formulas, the product rule, and the derivative of the inverse at
an invertible matrix.
-/

public section

namespace OAI.Analysis

open Matrix

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {x : E}

section Entrywise

open scoped Matrix.Norms.Elementwise

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {A : E → Matrix m n F}

omit [Fintype m] in
lemma differentiableAt_matrix_iff :
    DifferentiableAt 𝕜 A x ↔ ∀ i j, DifferentiableAt 𝕜 (fun y => A y i j) x := by
  exact differentiableAt_pi.trans (forall_congr' fun i => differentiableAt_pi)

omit [Fintype m] in
lemma DifferentiableAt.matrix_apply (hA : DifferentiableAt 𝕜 A x) (i : m) (j : n) :
    DifferentiableAt 𝕜 (fun y => A y i j) x :=
  differentiableAt_matrix_iff.mp hA i j

omit [Fintype m] in
lemma fderiv_fun_matrix_entry_apply (hA : DifferentiableAt 𝕜 A x) (v : E) (i : m) (j : n) :
    fderiv 𝕜 (fun y => A y i j) x v = fderiv 𝕜 A x v i j := by
  have h : DifferentiableAt 𝕜 (fun y => A y i) x := differentiableAt_pi.mp hA i
  rw [fderiv_apply h j, fderiv_apply hA i]
  rfl

end Entrywise

section Multiplication

open scoped Matrix.Norms.Elementwise

variable [CompleteSpace 𝕜] {A : E → Matrix m n 𝕜}

lemma fderiv_fun_matrix_mul_apply {B : E → Matrix n p 𝕜}
    (hA : DifferentiableAt 𝕜 A x) (hB : DifferentiableAt 𝕜 B x) (v : E) :
    fderiv 𝕜 (fun y => A y * B y) x v =
      fderiv 𝕜 A x v * B x + A x * fderiv 𝕜 B x v := by
  rw [add_comm]
  exact DFunLike.congr_fun ((mulLinearMap 𝕜).toContinuousBilinearMap.fderiv_of_bilinear hA hB) v

end Multiplication

section Inversion

open scoped Matrix.Norms.Operator

variable [CompleteSpace 𝕜] [DecidableEq n] {A : E → Matrix n n 𝕜}

lemma DifferentiableAt.matrix_inv (hA : DifferentiableAt 𝕜 A x) (h : IsUnit (A x)) :
    DifferentiableAt 𝕜 (fun y => (A y)⁻¹) x := by
  have := FiniteDimensional.complete 𝕜 (Matrix n n 𝕜)
  simp_rw [nonsing_inv_eq_ringInverse]
  exact hA.inverse h

lemma fderiv_fun_matrix_inv_apply (hA : DifferentiableAt 𝕜 A x)
    (h : IsUnit (A x)) (v : E) :
    fderiv 𝕜 (fun y => (A y)⁻¹) x v =
      -((A x)⁻¹ * fderiv 𝕜 A x v * (A x)⁻¹) := by
  have := FiniteDimensional.complete 𝕜 (Matrix n n 𝕜)
  simp_rw [nonsing_inv_eq_ringInverse]
  rw [show Ring.inverse (A x) = _ from Ring.inverse_unit h.unit]
  exact DFunLike.congr_fun
    ((hasFDerivAt_ringInverse h.unit).comp x hA.hasFDerivAt).fderiv v

end Inversion

end OAI.Analysis
