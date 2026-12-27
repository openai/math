module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Invertible (rectangular) matrices

`MIso m n R` — a matrix and a two-sided inverse. This is much like
`(Matrix m m R)ˣ` but the indices `m` and `n` needn't coincide syntactically.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open scoped Matrix Kronecker

/-- An invertible matrix. -/
structure MIso (m n R : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Semiring R] where
  val : Matrix m n R
  inv : Matrix n m R
  val_inv : val * inv = 1
  inv_val : inv * val = 1

namespace MIso

variable {l m n p R S T : Type*}
  [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

section Semiring
variable [Semiring R] [Semiring S] [Semiring T]

attribute [simp] val_inv inv_val

section Cancel
variable {k : Type*} (A : MIso m n R)

@[simp] lemma val_inv_mul (M : Matrix m k R) :
    A.val * (A.inv * M) = M := by rw [← Matrix.mul_assoc, val_inv, Matrix.one_mul]

@[simp] lemma inv_val_mul (M : Matrix n k R) :
    A.inv * (A.val * M) = M := by rw [← Matrix.mul_assoc, inv_val, Matrix.one_mul]

@[simp] lemma mul_val_inv (M : Matrix k m R) :
    M * A.val * A.inv = M := by rw [Matrix.mul_assoc, val_inv, Matrix.mul_one]

@[simp] lemma mul_inv_val (M : Matrix k n R) :
    M * A.inv * A.val = M := by rw [Matrix.mul_assoc, inv_val, Matrix.mul_one]

@[simp] lemma val_inv_mulVec (x : m → R) :
    A.val *ᵥ A.inv *ᵥ x = x := by rw [Matrix.mulVec_mulVec, val_inv, Matrix.one_mulVec]

@[simp] lemma inv_val_mulVec (x : n → R) :
    A.inv *ᵥ A.val *ᵥ x = x := by rw [Matrix.mulVec_mulVec, inv_val, Matrix.one_mulVec]

lemma val_mul_cancel {M N : Matrix n k R} (h : A.val * M = A.val * N) : M = N := by
  rw [← inv_val_mul A M, h, inv_val_mul]

lemma mul_val_cancel {M N : Matrix k m R} (h : M * A.val = N * A.val) : M = N := by
  rw [← mul_val_inv A M, h, mul_val_inv]

lemma inv_mul_eq_iff_eq_val_mul (M : Matrix m k R) (N : Matrix n k R) :
    A.inv * M = N ↔ M = A.val * N :=
  ⟨fun h => by rw [← h, val_inv_mul], fun h => by rw [h, inv_val_mul]⟩

lemma val_mul_eq_iff_eq_inv_mul (M : Matrix n k R) (N : Matrix m k R) :
    A.val * M = N ↔ M = A.inv * N :=
  ⟨fun h => by rw [← h, inv_val_mul], fun h => by rw [h, val_inv_mul]⟩

lemma mul_inv_eq_iff_eq_mul_val (M : Matrix k n R) (N : Matrix k m R) :
    M * A.inv = N ↔ M = N * A.val :=
  ⟨fun h => by rw [← h, mul_inv_val], fun h => by rw [h, mul_val_inv]⟩

lemma mul_val_eq_iff_eq_mul_inv (M : Matrix k m R) (N : Matrix k n R) :
    M * A.val = N ↔ M = N * A.inv :=
  ⟨fun h => by rw [← h, mul_val_inv], fun h => by rw [h, mul_inv_val]⟩

end Cancel

@[ext] lemma ext {A B : MIso m n R} (h : A.val = B.val) : A = B := by
  have : A.inv = B.inv := A.val_mul_cancel (by rw [val_inv, h, val_inv])
  cases A; cases B
  congr

lemma val_injective : Function.Injective (val : MIso m n R → _) := fun _ _ => ext

/-- Swapping a matrix and its inverse. -/
def symm (A : MIso m n R) : MIso n m R := ⟨A.inv, A.val, A.inv_val, A.val_inv⟩

lemma val_symm (A : MIso m n R) : A.symm.val = A.inv := rfl
lemma inv_symm (A : MIso m n R) : A.symm.inv = A.val := rfl

@[simp] lemma symm_symm (A : MIso m n R) : A.symm.symm = A := rfl

instance : One (MIso n n R) := ⟨⟨1, 1, Matrix.one_mul _, Matrix.one_mul _⟩⟩

lemma val_one : (1 : MIso n n R).val = 1 := rfl
lemma inv_one : (1 : MIso n n R).inv = 1 := rfl

@[simp] lemma symm_one : (1 : MIso n n R).symm = 1 := rfl

instance : HMul (MIso l m R) (MIso m n R) (MIso l n R) where
  hMul A B := ⟨A.val * B.val, B.inv * A.inv,
    by rw [Matrix.mul_assoc, val_inv_mul, val_inv],
    by rw [Matrix.mul_assoc, inv_val_mul, inv_val]⟩

lemma val_mul (A : MIso l m R) (B : MIso m n R) :
    (A * B).val = A.val * B.val := rfl

lemma inv_mul (A : MIso l m R) (B : MIso m n R) :
    (A * B).inv = B.inv * A.inv := rfl

lemma symm_mul (A : MIso l m R) (B : MIso m n R) : (A * B).symm = B.symm * A.symm := rfl

@[simp] lemma one_mul (A : MIso m n R) : (1 : MIso m m R) * A = A := ext (Matrix.one_mul _)
@[simp] lemma mul_one (A : MIso m n R) : A * (1 : MIso n n R) = A := ext (Matrix.mul_one _)

lemma mul_assoc (A : MIso l m R) (B : MIso m n R) (C : MIso n p R) :
    A * B * C = A * (B * C) := ext (Matrix.mul_assoc ..)

@[simp] lemma mul_symm (A : MIso m n R) : A * A.symm = 1 := ext A.val_inv
@[simp] lemma symm_mul_self (A : MIso m n R) : A.symm * A = 1 := ext A.inv_val

@[simp] lemma mul_symm_mul (A : MIso m n R) (B : MIso m p R) :
    A * (A.symm * B) = B := by rw [← mul_assoc, mul_symm, one_mul]

@[simp] lemma symm_mul_mul (A : MIso m n R) (B : MIso n p R) :
    A.symm * (A * B) = B := by rw [← mul_assoc, symm_mul_self, one_mul]

/-- Units for square matrices. -/
def toUnit (A : MIso m m R) : (Matrix m m R)ˣ := ⟨A.val, A.inv, A.val_inv, A.inv_val⟩

lemma isUnit_val (A : MIso m m R) : IsUnit A.val := A.toUnit.isUnit
lemma isUnit_inv (A : MIso m m R) : IsUnit A.inv := A.symm.isUnit_val

/-- Units as MIso. -/
def ofUnit (A : (Matrix m m R)ˣ) : MIso m m R := ⟨A.val, A.inv, A.val_inv, A.inv_val⟩

noncomputable def ofIsUnit (A : Matrix m m R) (h : IsUnit A) : MIso m m R := ofUnit h.unit

lemma val_ofIsUnit (A : Matrix m m R) (h : IsUnit A) : (ofIsUnit A h).val = A := rfl

section Map
variable {F : Type*} [FunLike F R S] [RingHomClass F R S]

/-- Transport along a ring map. -/
def map (A : MIso m n R) (f : F) : MIso m n S :=
  ⟨A.val.map f, A.inv.map f,
    by rw [← Matrix.map_mul, val_inv]; exact Matrix.map_one _ (map_zero f) (map_one f),
    by rw [← Matrix.map_mul, inv_val]; exact Matrix.map_one _ (map_zero f) (map_one f)⟩

lemma val_map (A : MIso m n R) (f : F) : (A.map f).val = A.val.map f := rfl
lemma inv_map (A : MIso m n R) (f : F) : (A.map f).inv = A.inv.map f := rfl

lemma map_symm (A : MIso m n R) (f : F) : A.symm.map f = (A.map f).symm := rfl

lemma map_one (f : F) : (1 : MIso m m R).map f = 1 :=
  ext (Matrix.map_one _ (map_zero f) (_root_.map_one f))

lemma map_mul (A : MIso l m R) (B : MIso m n R) (f : F) :
    (A * B).map f = A.map f * B.map f := ext Matrix.map_mul

lemma map_map (A : MIso m n R) (f : R →+* S) (g : S →+* T) :
    (A.map f).map g = A.map (g.comp f) := rfl

lemma map_id (A : MIso m n R) : A.map (RingHom.id R) = A := rfl

lemma map_injective {f : F} (hf : Function.Injective f) :
    Function.Injective (fun A : MIso m n R => A.map f) :=
  fun _ _ h => ext (Matrix.map_injective hf (congrArg val h))

end Map

variable {l' m' n' : Type*} [Fintype l'] [DecidableEq l']
  [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']

variable {F : Type*} [FunLike F R S] [RingHomClass F R S]

/-- Reindexing (equivalences from new to old indices). -/
def submatrix (A : MIso m n R) (e : m' ≃ m) (d : n' ≃ n) : MIso m' n' R :=
  ⟨A.val.submatrix e d, A.inv.submatrix d e,
    by rw [Matrix.submatrix_mul_equiv, val_inv, Matrix.submatrix_one _ e.injective],
    by rw [Matrix.submatrix_mul_equiv, inv_val, Matrix.submatrix_one _ d.injective]⟩

lemma val_submatrix (A : MIso m n R) (e : m' ≃ m) (d : n' ≃ n) :
    (A.submatrix e d).val = A.val.submatrix e d := rfl

lemma inv_submatrix (A : MIso m n R) (e : m' ≃ m) (d : n' ≃ n) :
    (A.submatrix e d).inv = A.inv.submatrix d e := rfl

lemma map_submatrix (A : MIso m n R) (e : m' ≃ m) (d : n' ≃ n) (f : F) :
    (A.submatrix e d).map f = (A.map f).submatrix e d := rfl

lemma submatrix_mul (A : MIso l m R) (B : MIso m n R)
    (e₁ : l' ≃ l) (e₂ : m' ≃ m) (e₃ : n' ≃ n) :
    (A * B).submatrix e₁ e₃ = A.submatrix e₁ e₂ * B.submatrix e₂ e₃ :=
  ext (Matrix.submatrix_mul_equiv ..).symm

lemma submatrix_one (e : m' ≃ m) : (1 : MIso m m R).submatrix e e = 1 :=
  ext (Matrix.submatrix_one _ e.injective)

variable (R) in
/-- Permutation matrix from an equivalence. Pullback convention:
`(perm R e).val *ᵥ x = x ∘ e`. -/
def perm (e : m ≃ n) : MIso m n R :=
  (1 : MIso n n R).submatrix e (.refl n)

lemma val_perm (e : m ≃ n) : (perm R e).val = (1 : Matrix n n R).submatrix e id := rfl

lemma inv_perm (e : m ≃ n) : (perm R e).inv = (1 : Matrix n n R).submatrix id e := rfl

lemma symm_perm (e : m ≃ n) : (perm R e).symm = perm R e.symm := by
  apply ext
  rw [val_symm, inv_perm, val_perm]
  exact Matrix.ext fun i j => by
    simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply, Equiv.symm_apply_eq]

lemma map_perm (e : m ≃ n) (f : F) : (perm R e).map f = perm S e := by
  unfold perm; rw [map_submatrix, map_one]

lemma val_perm_mul {k : Type*} (e : m ≃ n) (M : Matrix n k R) :
    (perm R e).val * M = M.submatrix e id := by
  rw [val_perm]
  change Matrix.submatrix 1 e (Equiv.refl n) * M.submatrix (Equiv.refl n) id = _
  rw [Matrix.submatrix_mul_equiv, Matrix.one_mul]

lemma mul_inv_perm {k : Type*} (e : m ≃ n) (M : Matrix k n R) :
    M * (perm R e).inv = M.submatrix id e := by
  rw [inv_perm]
  change M.submatrix id (Equiv.refl n) * Matrix.submatrix 1 (Equiv.refl n) e = _
  rw [Matrix.submatrix_mul_equiv, Matrix.mul_one]

/-- Block sum. -/
def sum (A : MIso m n R) (B : MIso m' n' R) : MIso (m ⊕ m') (n ⊕ n') R where
  val := Matrix.fromBlocks A.val 0 0 B.val
  inv := Matrix.fromBlocks A.inv 0 0 B.inv
  val_inv := by
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, val_inv, add_zero,
      zero_add, Matrix.fromBlocks_one]
  inv_val := by
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, inv_val, add_zero,
      zero_add, Matrix.fromBlocks_one]

lemma val_sum (A : MIso m n R) (B : MIso m' n' R) :
    (A.sum B).val = Matrix.fromBlocks A.val 0 0 B.val := rfl

lemma inv_sum (A : MIso m n R) (B : MIso m' n' R) :
    (A.sum B).inv = Matrix.fromBlocks A.inv 0 0 B.inv := rfl

lemma symm_sum (A : MIso m n R) (B : MIso m' n' R) :
    (A.sum B).symm = A.symm.sum B.symm := rfl

lemma map_sum (A : MIso m n R) (B : MIso m' n' R) (f : F) :
    (A.sum B).map f = (A.map f).sum (B.map f) := by
  apply ext
  simp only [val_map, val_sum, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero f)]

lemma mul_sum_mul (A : MIso l m R) (B : MIso m n R) (A' : MIso l' m' R) (B' : MIso m' n' R) :
    (A * B).sum (A' * B') = A.sum A' * B.sum B' := by
  apply ext
  simp only [val_sum, val_mul, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]

lemma one_sum_one : (1 : MIso m m R).sum (1 : MIso n n R) = 1 := ext Matrix.fromBlocks_one

/-- Invertible diagonal matrix. -/
def diagonal (d : m → Rˣ) : MIso m m R :=
  ⟨Matrix.diagonal fun i => d i, Matrix.diagonal fun i => ↑((d i)⁻¹),
    by simp only [Matrix.diagonal_mul_diagonal, Units.mul_inv, Matrix.diagonal_one],
    by simp only [Matrix.diagonal_mul_diagonal, Units.inv_mul, Matrix.diagonal_one]⟩

lemma val_diagonal (d : m → Rˣ) : (diagonal d).val = Matrix.diagonal (fun i => ↑(d i)) := rfl

lemma inv_diagonal (d : m → Rˣ) :
    (diagonal d).inv = Matrix.diagonal (fun i => ↑((d i)⁻¹)) := rfl

lemma map_diagonal (d : m → Rˣ) (f : R →+* S) :
    (diagonal d).map f = diagonal (fun i => Units.map f (d i)) :=
  ext (Matrix.diagonal_map (_root_.map_zero f))

lemma diagonal_one : diagonal (fun _ : m => (1 : Rˣ)) = 1 := ext Matrix.diagonal_one

lemma diagonal_mul (d e : m → Rˣ) :
    diagonal (fun i => d i * e i) = diagonal d * diagonal e :=
  ext (Matrix.diagonal_mul_diagonal ..).symm

end Semiring

section CommSemiring
variable [CommSemiring R] [CommSemiring S] {F : Type*} [FunLike F R S] [RingHomClass F R S]

/-- Contragredient. -/
def dual (A : MIso m n R) : MIso m n R :=
  ⟨A.invᵀ, A.valᵀ,
    by rw [← Matrix.transpose_mul, val_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, inv_val, Matrix.transpose_one]⟩

lemma val_dual (A : MIso m n R) : A.dual.val = A.invᵀ := rfl

lemma inv_dual (A : MIso m n R) : A.dual.inv = A.valᵀ := rfl

lemma dual_dual (A : MIso m n R) : A.dual.dual = A := rfl

lemma dual_one : (1 : MIso m m R).dual = 1 := ext Matrix.transpose_one

lemma dual_mul (A : MIso l m R) (B : MIso m n R) :
    (A * B).dual = A.dual * B.dual := ext (Matrix.transpose_mul ..)

lemma symm_dual (A : MIso m n R) : A.dual.symm = A.symm.dual := rfl

lemma map_dual (A : MIso m n R) (f : F) : A.dual.map f = (A.map f).dual := rfl

variable {l' m' n' : Type*} [Fintype l'] [DecidableEq l']
  [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']

/-- Kronecker product. -/
def tensor (A : MIso m n R) (B : MIso m' n' R) : MIso (m × m') (n × n') R :=
  ⟨A.val ⊗ₖ B.val, A.inv ⊗ₖ B.inv,
    by rw [← Matrix.mul_kronecker_mul, val_inv, val_inv, Matrix.one_kronecker_one],
    by rw [← Matrix.mul_kronecker_mul, inv_val, inv_val, Matrix.one_kronecker_one]⟩

lemma val_tensor (A : MIso m n R) (B : MIso m' n' R) :
    (A.tensor B).val = A.val ⊗ₖ B.val := rfl

lemma inv_tensor (A : MIso m n R) (B : MIso m' n' R) :
    (A.tensor B).inv = A.inv ⊗ₖ B.inv := rfl

lemma symm_tensor (A : MIso m n R) (B : MIso m' n' R) :
    (A.tensor B).symm = A.symm.tensor B.symm := rfl

lemma map_tensor (A : MIso m n R) (B : MIso m' n' R) (f : F) :
    (A.tensor B).map f = (A.map f).tensor (B.map f) :=
  ext (Matrix.ext fun _ _ => _root_.map_mul f ..)

lemma mul_tensor_mul (A : MIso l m R) (B : MIso m n R)
    (A' : MIso l' m' R) (B' : MIso m' n' R) :
    (A * B).tensor (A' * B') = A.tensor A' * B.tensor B' :=
  ext (Matrix.mul_kronecker_mul ..)

lemma one_tensor_one : (1 : MIso m m R).tensor (1 : MIso n n R) = 1 :=
  ext Matrix.one_kronecker_one

noncomputable section

/-- The linear isomorphism represented by a matrix. -/
def toLinearEquiv (A : MIso m n R) : (n → R) ≃ₗ[R] (m → R) where
  __ := A.val.mulVecLin
  invFun := A.inv.mulVec
  left_inv := A.inv_val_mulVec
  right_inv := A.val_inv_mulVec

lemma toLinearEquiv_apply (A : MIso m n R) (x : n → R) :
    A.toLinearEquiv x = A.val *ᵥ x := rfl

lemma toLinearEquiv_symm_apply (A : MIso m n R) (x : m → R) :
    A.toLinearEquiv.symm x = A.inv *ᵥ x := rfl

/-- The matrix representing a linear isomorphism. -/
def ofLinearEquiv (e : (n → R) ≃ₗ[R] (m → R)) : MIso m n R where
  val := LinearMap.toMatrix' e
  inv := LinearMap.toMatrix' e.symm
  val_inv := by rw [← LinearMap.toMatrix'_comp]; simp
  inv_val := by rw [← LinearMap.toMatrix'_comp]; simp

lemma ofLinearEquiv_mulVec (e : (n → R) ≃ₗ[R] (m → R)) (x : n → R) :
    (ofLinearEquiv e).val *ᵥ x = e x :=
  DFunLike.congr_fun (Matrix.toLin'.apply_symm_apply _) _

lemma toLinearEquiv_ofLinearEquiv (e : (n → R) ≃ₗ[R] (m → R)) :
    (ofLinearEquiv e).toLinearEquiv = e :=
  LinearEquiv.ext (ofLinearEquiv_mulVec _)

lemma ofLinearEquiv_toLinearEquiv (A : MIso m n R) :
    ofLinearEquiv A.toLinearEquiv = A := ext (Matrix.toLin'.symm_apply_apply _)

end

end CommSemiring

end MIso
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
