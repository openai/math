module

public import OAI.Analysis.MatrixCalculus
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Derivatives of matrix operations

Block matrices, transposes, and Kronecker products under the elementwise norm.
-/

open Matrix
open scoped Kronecker
open OAI.NumberTheory.Transcendence.MatrixAnalytic

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {x : E}

public section

section
open scoped Matrix.Norms.Elementwise

namespace OAI.Analysis

lemma AnalyticAt.matrix_kronecker {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]
    {A : E → Matrix m n R} {B : E → Matrix p q R}
    (hA : AnalyticAt 𝕜 A x) (hB : AnalyticAt 𝕜 B x) :
    AnalyticAt 𝕜 (fun y => A y ⊗ₖ B y) x :=
  analyticAt_matrix_iff.mpr fun i j =>
    (hA.matrix_apply i.1 j.1).fun_mul (hB.matrix_apply i.2 j.2)

end OAI.Analysis

namespace OAI.Analysis

open OAI.Analysis

section general

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {A : E → Matrix m n F}

lemma DifferentiableAt.matrix_transpose (hA : DifferentiableAt 𝕜 A x) :
    DifferentiableAt 𝕜 (fun y => (A y)ᵀ) x :=
  differentiableAt_matrix_iff.mpr fun i j => hA.matrix_apply j i

lemma fderiv_fun_matrix_transpose_apply (hA : DifferentiableAt 𝕜 A x) (v : E) :
    fderiv 𝕜 (fun y => (A y)ᵀ) x v = (fderiv 𝕜 A x v)ᵀ := by
  ext i j
  rw [← fderiv_fun_matrix_entry_apply hA.matrix_transpose, transpose_apply,
      ← fderiv_fun_matrix_entry_apply hA]
  rfl

variable {B : E → Matrix m q F} {C : E → Matrix p n F} {D : E → Matrix p q F}

omit [Fintype m] [Fintype p]

lemma DifferentiableAt.fromBlocks (hA : DifferentiableAt 𝕜 A x) (hB : DifferentiableAt 𝕜 B x)
    (hC : DifferentiableAt 𝕜 C x) (hD : DifferentiableAt 𝕜 D x) :
    DifferentiableAt 𝕜 (fun y => fromBlocks (A y) (B y) (C y) (D y)) x := by
  rw [differentiableAt_matrix_iff]
  rintro (i|i) (j|j)
  · exact hA.matrix_apply i j
  · exact hB.matrix_apply i j
  · exact hC.matrix_apply i j
  · exact hD.matrix_apply i j

lemma fderiv_fun_fromBlocks_apply (hA : DifferentiableAt 𝕜 A x) (hB : DifferentiableAt 𝕜 B x)
    (hC : DifferentiableAt 𝕜 C x) (hD : DifferentiableAt 𝕜 D x) (v : E) :
    fderiv 𝕜 (fun y => fromBlocks (A y) (B y) (C y) (D y)) x v =
      fromBlocks (fderiv 𝕜 A x v) (fderiv 𝕜 B x v) (fderiv 𝕜 C x v) (fderiv 𝕜 D x v) := by
  ext i j
  rw [← fderiv_fun_matrix_entry_apply (hA.fromBlocks hB hC hD)]
  cases i <;> cases j
  · exact fderiv_fun_matrix_entry_apply hA _ _ _
  · exact fderiv_fun_matrix_entry_apply hB _ _ _
  · exact fderiv_fun_matrix_entry_apply hC _ _ _
  · exact fderiv_fun_matrix_entry_apply hD _ _ _

end general

variable [CompleteSpace 𝕜]

section bilinear

variable {F G H : Type*}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  {f : E → F} {g : E → G}

lemma differentiableAt_bilinear (B : F →ₗ[𝕜] G →ₗ[𝕜] H)
    (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) :
    DifferentiableAt 𝕜 (fun y => B (f y) (g y)) x :=
  (B.toContinuousBilinearMap.hasFDerivAt_of_bilinear
    hf.hasFDerivAt hg.hasFDerivAt).differentiableAt

lemma fderiv_fun_bilinear_apply (B : F →ₗ[𝕜] G →ₗ[𝕜] H)
    (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) (v : E) :
    fderiv 𝕜 (fun y => B (f y) (g y)) x v =
      B (fderiv 𝕜 f x v) (g x) + B (f x) (fderiv 𝕜 g x v) := by
  rw [add_comm]
  exact DFunLike.congr_fun (B.toContinuousBilinearMap.fderiv_of_bilinear hf hg) v

end bilinear

section

variable {A : E → Matrix m n 𝕜}

lemma DifferentiableAt.matrix_mul {B : E → Matrix n p 𝕜}
    (hA : DifferentiableAt 𝕜 A x) (hB : DifferentiableAt 𝕜 B x) :
    DifferentiableAt 𝕜 (fun y => A y * B y) x :=
  differentiableAt_bilinear (mulLinearMap 𝕜) hA hB

lemma DifferentiableAt.matrix_mulVec {B : E → n → 𝕜}
    (hA : DifferentiableAt 𝕜 A x) (hB : DifferentiableAt 𝕜 B x) :
    DifferentiableAt 𝕜 (fun y => A y *ᵥ B y) x :=
  differentiableAt_bilinear (mulVecBilin 𝕜 𝕜) hA hB

lemma fderiv_fun_mulVec_apply {B : E → n → 𝕜}
    (hA : DifferentiableAt 𝕜 A x) (hB : DifferentiableAt 𝕜 B x) (v : E) :
    fderiv 𝕜 (fun y => A y *ᵥ B y) x v =
      fderiv 𝕜 A x v *ᵥ B x + A x *ᵥ fderiv 𝕜 B x v :=
  fderiv_fun_bilinear_apply (mulVecBilin 𝕜 𝕜) hA hB v

lemma DifferentiableAt.matrix_kronecker {B : E → Matrix p q 𝕜}
    (hA : DifferentiableAt 𝕜 A x) (hB : DifferentiableAt 𝕜 B x) :
    DifferentiableAt 𝕜 (fun y => A y ⊗ₖ B y) x :=
  differentiableAt_bilinear kroneckerBilinear hA hB

lemma fderiv_fun_kronecker_apply {B : E → Matrix p q 𝕜}
    (hA : DifferentiableAt 𝕜 A x) (hB : DifferentiableAt 𝕜 B x) (v : E) :
    fderiv 𝕜 (fun y => A y ⊗ₖ B y) x v =
      fderiv 𝕜 A x v ⊗ₖ B x + A x ⊗ₖ fderiv 𝕜 B x v :=
  fderiv_fun_bilinear_apply kroneckerBilinear hA hB v

end

end OAI.Analysis

end
