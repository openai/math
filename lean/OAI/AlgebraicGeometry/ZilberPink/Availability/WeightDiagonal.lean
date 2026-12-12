module

public import OAI.NumberTheory.Transcendence.Groups.WeightedBasis
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix

/-!
# Weight diagonals under tensor operations

Adapted from Groups.Arith.Finiteness.Tensor;
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

variable {R : Type*} [CommRing R]
variable {i j : Type} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]

variable (p : i → ℤ) (q : j → ℤ) (z : Rˣ)

lemma weightDiag_zero :
    weightDiag (fun _ : i => 0) z = 1 := by
  apply Units.ext
  simp [weightDiag_val]

lemma weightDiag_add (q : i → ℤ) :
    weightDiag (p + q) z = weightDiag p z * weightDiag q z := by
  apply Units.ext
  simp [weightDiag_val, diagonal_mul_diagonal, _root_.zpow_add]

lemma weightDiag_sum :
    weightDiag (Sum.elim p q) z = glSum (weightDiag p z, weightDiag q z) := by
  ext (i|i) (j|j) <;> simp [glSum_val, weightDiag_val, diagonal_apply]

lemma weightDiag_tens :
    weightDiag (fun r : i × j => p r.1 + q r.2) z =
      glTens (weightDiag p z, weightDiag q z) := by
  apply Units.ext
  rw [glTens_val, weightDiag_val, weightDiag_val, weightDiag_val,
    diagonal_kronecker_diagonal]
  exact congrArg diagonal (funext fun r =>
    congrArg Units.val (_root_.zpow_add z (p r.1) (q r.2)))

lemma weightDiag_dual :
    weightDiag (-p) z = glDual (weightDiag p z) := by
  apply Units.ext
  rw [glDual_val, ← map_inv, weightDiag_val, weightDiag_val, diagonal_transpose]
  simp [_root_.zpow_neg]

end OAI.AlgebraicGeometry.ZilberPink.Availability
