module
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops

/-!
# Duality of coefficient matrices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open scoped _root_.Matrix Kronecker

namespace Matrix
open _root_.Matrix

variable (R n : Type*) [Semiring R] [DecidableEq n]

def evalMat : Matrix Unit (n × n) R := of fun _ j => if j.1 = j.2 then 1 else 0

def coevalMat : Matrix (n × n) Unit R := (evalMat R n)ᵀ

@[simp] lemma evalMat_apply (u : Unit) (ij : n × n) :
    evalMat R n u ij = if ij.1 = ij.2 then 1 else 0 := rfl

@[simp] lemma coevalMat_apply (ij : n × n) (u : Unit) :
    coevalMat R n ij u = if ij.1 = ij.2 then 1 else 0 := rfl

@[simp] lemma transpose_evalMat : (evalMat R n)ᵀ = coevalMat R n := rfl

@[simp] lemma transpose_coevalMat : (coevalMat R n)ᵀ = evalMat R n := rfl

variable {R}

@[simp] lemma evalMat_mul {k : Type*} [Fintype n] (M : Matrix (n × n) k R) (u : Unit) (i : k) :
    (evalMat R n * M) u i = ∑ j, M (j,j) i := by
  simp [mul_apply, Fintype.sum_prod_type]

@[simp] lemma mul_coevalMat {k : Type*} [Fintype n] (M : Matrix k (n × n) R) (i : k) (u : Unit) :
    (M * coevalMat R n) i u = ∑ j, M i (j,j) := by
  simp [mul_apply, Fintype.sum_prod_type]

lemma evalMat_kron {i j : Type*} [Fintype n] (A : Matrix n i R) (B : Matrix n j R)
    (u : Unit) (p : i × j) :
    (evalMat R n * (A ⊗ₖ B)) u p = (Aᵀ * B) p.1 p.2 := by
  rw [evalMat_mul]
  rfl

lemma kron_coevalMat {i j : Type*} [Fintype n] (A : Matrix i n R) (B : Matrix j n R)
    (p : i × j) (u : Unit) :
    ((A ⊗ₖ B) * coevalMat R n) p u = (A * Bᵀ) p.1 p.2 := by
  rw [mul_coevalMat]
  rfl

variable (S : Type*) [Ring S]

@[simp] lemma cast_evalMat : (evalMat ℤ n).castInt S = evalMat S n := by
  ext
  simp [castInt]

@[simp] lemma cast_coevalMat : (coevalMat ℤ n).castInt S = coevalMat S n := by
  ext
  simp [castInt]

end Matrix

namespace BSD.P4.Coeff

open CategoryTheory

variable (A : Coeff)

def ev : A.dual.tensor A ⟶ unit where
  matrix := Matrix.evalMat ℤ A.ι
  isEquivariant p g := by
    rw [tensor_act, dual_act, triv_act, Matrix.one_mul, Matrix.cast_evalMat]
    ext
    rw [Matrix.evalMat_kron, Matrix.transpose_transpose, ← map_mul (A.act p) g⁻¹ g, inv_mul_cancel, map_one,
      Matrix.one_apply, Matrix.evalMat_apply]

def coev : unit ⟶ A.tensor A.dual where
  matrix := Matrix.coevalMat ℤ A.ι
  isEquivariant p g := by
    rw [tensor_act, dual_act, triv_act, Matrix.mul_one, Matrix.cast_coevalMat]
    ext
    rw [Matrix.kron_coevalMat, Matrix.transpose_transpose, ← map_mul, mul_inv_cancel, map_one,
      Matrix.one_apply, Matrix.coevalMat_apply]

@[simp] lemma ev_matrix : A.ev.matrix = Matrix.evalMat ℤ A.ι := rfl
@[simp] lemma coev_matrix : A.coev.matrix = Matrix.coevalMat ℤ A.ι := rfl

end BSD.P4.Coeff

end OAI.NumberTheory.BirchSwinnertonDyer
