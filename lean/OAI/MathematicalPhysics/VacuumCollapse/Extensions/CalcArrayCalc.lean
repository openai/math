module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Real calculus with `Matrix` (real or complex)

Lightweight lemmas for `Matrix` in elementwise norm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Extensions

public section
open Extensions

set_option autoImplicit false
open scoped _root_.Matrix Matrix.Norms.Elementwise

variable {m n R : Type*} [RCLike R] [Fintype n]
variable {p : Type*}

@[expose] noncomputable def Matrix.mulRealCLM [Fintype m] [Fintype p] :
    Matrix m n R →L[ℝ] Matrix n p R →L[ℝ] Matrix m p R :=
  (mulLinearMap ℝ).toContinuousBilinearMap

@[expose] noncomputable def Matrix.mulVecRealCLM [Fintype m] :
    Matrix m n R →L[ℝ] (n → R) →L[ℝ] (m → R) :=
  (Matrix.mulVecBilin ℝ ℝ).toContinuousBilinearMap

section
variable [Fintype m] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {k : WithTop ℕ∞}

set_option backward.isDefEq.respectTransparency.types false in
lemma contDiffAt_matrix {A : E → Matrix m n R} :
    ContDiffAt ℝ k A x ↔ ∀ i j, ContDiffAt ℝ k (fun y => A y i j) x := by
  change ContDiffAt ℝ k (show E → m → n → R from A) x ↔ _
  simp only [contDiffAt_pi]

lemma ContDiffAt.mulVec {A : E → Matrix m n R} {v : E → n → R}
    (hA : ContDiffAt ℝ k A x) (hv : ContDiffAt ℝ k v x) :
    ContDiffAt ℝ k (fun y => A y *ᵥ v y) x :=
  contDiffAt_pi.mpr fun i =>
    ContDiffAt.sum fun j _ => (contDiffAt_matrix.mp hA i j).mul (contDiffAt_pi.mp hv j)

lemma ContDiffAt.matrix_mul_vc [Fintype p] {A : E → Matrix m n R} {B : E → Matrix n p R}
    (hA : ContDiffAt ℝ k A x) (hB : ContDiffAt ℝ k B x) :
    ContDiffAt ℝ k (fun y => A y * B y) x :=
  contDiffAt_matrix.mpr fun i j =>
    ContDiffAt.sum fun k _ => (contDiffAt_matrix.mp hA i k).mul (contDiffAt_matrix.mp hB k j)

variable [DecidableEq n] {A : E → Matrix n n R}

lemma ContDiffAt.matrix_det_vc (hA : ContDiffAt ℝ k A x) :
    ContDiffAt ℝ k (fun y => (A y).det) x := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun _ _ => contDiffAt_const.mul <|
    contDiffAt_prod fun _ _ => contDiffAt_matrix.mp hA _ _

lemma ContDiffAt.matrix_inv_vc (hA : ContDiffAt ℝ k A x) (hne : (A x).det ≠ 0) :
    ContDiffAt ℝ k (fun y => (A y)⁻¹) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  apply (hA.matrix_det_vc.inv hne).smul
  refine contDiffAt_matrix.mpr fun i j => ?_
  simp only [Matrix.adjugate_apply]
  refine ContDiffAt.matrix_det_vc (contDiffAt_matrix.mpr fun r s => ?_)
  by_cases hr : r = j
  · simpa only [hr, Matrix.updateRow_self] using contDiffAt_const
  · simpa only [Matrix.updateRow_ne hr] using contDiffAt_matrix.mp hA r s

end

variable {A : ℝ → Matrix m n R} {A' : Matrix m n R} {t : ℝ}

lemma HasDerivAt.matrix_mul_vc [Fintype m] [Fintype p]
    {B : ℝ → Matrix n p R} {B' : Matrix n p R}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun u => A u * B u) (A' * B t + A t * B') t := by
  rw [add_comm]
  exact ContinuousLinearMap.hasDerivAt_of_bilinear (B := Matrix.mulRealCLM) (fun _ => hA)
    (fun _ => hB)

lemma HasDerivAt.mulVec {v : ℝ → n → R} {v' : n → R}
    (hA : HasDerivAt A A' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun u => A u *ᵥ v u) (A' *ᵥ v t + A t *ᵥ v') t := by
  change HasDerivAt (show ℝ → m → n → R from A) A' t at hA
  apply hasDerivAt_pi.mpr; intro i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ =>
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) j).mul (hasDerivAt_pi.mp hv j)

lemma HasDerivAt.mulVec_const (hA : HasDerivAt A A' t) (v : n → R) :
    HasDerivAt (fun u => A u *ᵥ v) (A' *ᵥ v) t := by
  simpa using hA.mulVec (hasDerivAt_const _ v)

end

end OAI.MathematicalPhysics.VacuumCollapse.Extensions
