module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MIso

/-!
# More identities for invertible matrices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.MIso

open scoped Matrix

variable {l m n k R S : Type*}
  [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

section Semiring
variable [Semiring R]

lemma mul_mul_symm (A : MIso l m R) (B : MIso m n R) :
    A * B * B.symm = A := by rw [mul_assoc, mul_symm, mul_one]

lemma mul_symm_mul_self (A : MIso l m R) (B : MIso n m R) :
    A * B.symm * B = A := by rw [mul_assoc, symm_mul_self, mul_one]

lemma symm_mul_eq (A : MIso l m R) (B : MIso l n R) (C : MIso m n R) :
    A.symm * B = C ↔ B = A * C :=
  ⟨fun h => by rw [← h, mul_symm_mul], fun h => by rw [h, symm_mul_mul]⟩

lemma mul_symm_eq (A : MIso l m R) (B : MIso n m R) (C : MIso l n R) :
    A * B.symm = C ↔ A = C * B :=
  ⟨fun h => by rw [← h, mul_symm_mul_self], fun h => by rw [h, mul_mul_symm]⟩

lemma mul_left_cancel (A : MIso l m R) {B C : MIso m n R} (h : A * B = A * C) :
    B = C := by rw [← symm_mul_mul A B, h, symm_mul_mul]

lemma mul_right_cancel (A : MIso m n R) {B C : MIso l m R} (h : B * A = C * A) :
    B = C := by rw [← mul_mul_symm B A, h, mul_mul_symm]

lemma submatrix_eq (A : MIso l m R) (e : n ≃ l) (d : k ≃ m) :
    A.submatrix e d = perm R e * A * (perm R d).symm :=
  ext (by rw [val_mul, val_mul, val_symm, val_perm_mul, mul_inv_perm]; rfl)

lemma symm_diagonal (d : m → Rˣ) :
    (diagonal d).symm = diagonal (fun i => (d i)⁻¹) := ext rfl

variable (m) in
/-- Scalar matrix. -/
def scalar (u : Rˣ) : MIso m m R := diagonal fun _ => u

lemma val_scalar (u : Rˣ) : (scalar m u).val = (u : R) • 1 := by
  ext i j
  simp [scalar, val_diagonal, Matrix.diagonal_apply, Matrix.one_apply]

lemma symm_scalar (u : Rˣ) : (scalar m u).symm = scalar m u⁻¹ := symm_diagonal _

lemma inv_scalar (u : Rˣ) : (scalar m u).inv = (↑(u⁻¹) : R) • 1 :=
  by rw [← val_symm, symm_scalar, val_scalar]

lemma map_scalar [Semiring S] (u : Rˣ) (f : R →+* S) :
    (scalar m u).map f = scalar m (Units.map f u) := map_diagonal ..

lemma scalar_one : scalar m (1 : Rˣ) = 1 := diagonal_one

lemma scalar_mul (u v : Rˣ) : scalar m (u*v) = scalar m u * scalar m v :=
  diagonal_mul ..

end Semiring

section CommSemiring
variable [CommSemiring R]

lemma scalar_comm (u : Rˣ) (A : MIso m n R) :
    scalar m u * A = A * scalar n u :=
  ext (by
    simp only [val_mul, val_scalar, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul])

lemma scalar_tensor (u v : Rˣ) :
    (scalar m u).tensor (scalar n v) = scalar (m × n) (u*v) := by
  apply ext
  rw [val_tensor, val_scalar, val_scalar, val_scalar, Matrix.smul_kronecker,
    Matrix.kronecker_smul, smul_smul, Matrix.one_kronecker_one]
  rfl

end CommSemiring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.MIso
