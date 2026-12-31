module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Cholesky factor

A convenient choice of the matrix σ satisfying σᵀσ = A for positive-definite
real matrices A. We use this to write the spatial part of a wave operator as
a sum of squares. The elementary recursive construction is smooth (even
analytic), including as a function in an ambient matrix space.

See also Mathlib's LDL decomposition for more general decomposition results.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise ContDiff

local notation "M " n:max => Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

-- Top row of the factor; Schur complement of the top-left entry.

private def first (A : M (n + 1)) (i : Fin (n + 1)) := A 0 i / √(A 0 0)

private def tail (A : M (n + 1)) : M n :=
  of fun i j => A i.succ j.succ - first A i.succ * first A j.succ

/-- Upper Cholesky factor. -/
def cholesky : ∀ {n : ℕ}, M n → M n
  | 0, _ => 0
  | _ + 1, A =>
    let rest := cholesky (tail A)
    of (Fin.cases (first A) (fun i => Fin.cases 0 (rest i)))

private theorem pair_first {A : M (n + 1)} (h : A.PosDef) (i j : Fin (n + 1)) :
    first A i * first A j = A 0 i * (A 0 j / A 0 0) := by
  rw [first, first, div_mul_div_comm, Real.mul_self_sqrt h.diag_pos.le, mul_div_assoc]

private theorem zero_first {A : M (n + 1)} (h : A.PosDef) (j : Fin (n + 1)) :
    first A 0 * first A j = A 0 j := by
  rw [pair_first h]
  exact mul_div_cancel₀ _ h.diag_pos.ne'

-- A set of columns orthogonal in A to the initial coordinate vector.

private def remove (A : M (n + 1)) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  of (Fin.cases (fun j => -(A 0 j.succ / A 0 0))
    fun i j => if i = j then 1 else 0)

private theorem tail_posDef {A : M (n + 1)} (h : A.PosDef) : (tail A).PosDef := by
  have inj : Function.Injective (remove A).mulVec := by
    intro x y hxy
    ext i
    simpa [mulVec, dotProduct, remove] using congrFun hxy i.succ
  have col (i : Fin (n + 1)) (j : Fin n) :
      (A * remove A) i j = A i j.succ - first A i * first A j.succ := by
    rw [pair_first h, Matrix.mul_apply, Fin.sum_univ_succ]
    have : A i 0 = A 0 i := by simpa using h.isHermitian.apply 0 i
    simp [remove, this, sub_eq_neg_add]
  have ht : (remove A)ᴴ * A * remove A = tail A := by
    rw [Matrix.mul_assoc, conjTranspose_eq_transpose_of_trivial]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp_rw [col, zero_first h]
    simp [remove, tail]
  rw [← ht]
  exact h.conjTranspose_mul_mul_same inj

theorem cholesky_spec {A : M n} (h : A.PosDef) : (cholesky A)ᵀ * cholesky A = A := by
  induction n with
  | zero => ext i; exact Fin.elim0 i
  | succ n ih =>
    rw [cholesky]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    cases i using Fin.cases with
    | zero => simp [zero_first h]
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        simp
        rw [mul_comm, zero_first h]
        simpa using h.isHermitian.apply i.succ 0
      | succ j =>
        have := congrFun (congrFun (ih (tail_posDef h)) i) j
        rw [Matrix.mul_apply] at this
        simp only [Matrix.transpose_apply, of_apply, Fin.cases_zero, Fin.cases_succ]
        simp only [Matrix.transpose_apply] at this
        rw [this]
        exact add_sub_cancel _ _

theorem cholesky_one (n : ℕ) : cholesky (1 : M n) = 1 := by
  induction n with
  | zero => ext i; exact Fin.elim0 i
  | succ n ih =>
    have ht : tail (1 : M (n + 1)) = 1 := by
      ext
      simp [tail, first, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero _)]
    rw [cholesky, ht, ih]
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [first, Matrix.one_apply]

theorem det_cholesky_pos {A : M n} (h : A.PosDef) : 0 < (cholesky A).det := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm : (cholesky A).submatrix Fin.succ Fin.succ = cholesky (tail A) := by
      rw [cholesky]
      ext
      simp
    rw [det_succ_column_zero, Fin.sum_univ_succ]
    have hd : 0 < first A 0 := div_pos h.diag_pos (Real.sqrt_pos_of_pos h.diag_pos)
    have hpos := mul_pos hd (ih (tail_posDef h))
    rw [← hm] at hpos
    simpa [cholesky] using hpos

theorem isUnit_det_cholesky {A : M n} (h : A.PosDef) :
    IsUnit (cholesky A).det :=
  isUnit_iff_ne_zero.mpr (det_cholesky_pos h).ne'

private theorem cd_matrix {m : ℕ} {f : M m → M n} {x : M m} {k : ℕ∞ω} :
    ContDiffAt ℝ k f x ↔ ∀ i j, ContDiffAt ℝ k (fun y => f y i j) x := by
  exact contDiffAt_pi.trans (forall_congr' fun _ => contDiffAt_pi)

theorem contDiffAt_cholesky {k : ℕ∞ω} {A : M n} (h : A.PosDef) :
    ContDiffAt ℝ k cholesky A := by
  induction n with
  | zero =>
    exact cd_matrix.mpr fun i => Fin.elim0 i
  | succ n ih =>
    have he (i j : Fin (n + 1)) : ContDiffAt ℝ k (fun B => B i j) A :=
      cd_matrix.mp contDiffAt_id i j
    have hfirst (i) : ContDiffAt ℝ k (fun B => first B i) A := by
      have hp : 0 < A 0 0 := h.diag_pos
      exact (he 0 i).div ((he 0 0).sqrt hp.ne') (Real.sqrt_pos_of_pos hp).ne'
    have htail : ContDiffAt ℝ k tail A := cd_matrix.mpr fun i j =>
      (he i.succ j.succ).sub ((hfirst i.succ).mul (hfirst j.succ))
    have hrest := (ih (tail_posDef h)).comp A htail
    refine cd_matrix.mpr fun i j => ?_
    simp only [cholesky, of_apply]
    cases i using Fin.cases with
    | zero => exact hfirst j
    | succ i =>
      cases j using Fin.cases with
      | zero => exact contDiffAt_const
      | succ j => exact cd_matrix.mp hrest i j

theorem cholesky_upper (A : M n) (i j : Fin n) (h : j < i) : cholesky A i j = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact ((Fin.zero_le j).not_gt h).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => simp [cholesky]
      | succ j =>
        simpa [cholesky] using ih (tail A) i j (Fin.succ_lt_succ_iff.mp h)

theorem cholesky_diag_pos {A : M n} (h : A.PosDef) (i : Fin n) : 0 < cholesky A i i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [cholesky, of_apply, Fin.cases_zero]
      exact div_pos h.diag_pos (Real.sqrt_pos_of_pos h.diag_pos)
    | succ i =>
      simpa [cholesky] using ih (tail_posDef h) i

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
