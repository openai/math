module

public import OAI.Analysis.MatrixNorm

/-!
# Rectangular permutation matrices (covariant)

Wrapper API for Mathlib's PEquiv permutation matrix; multiplication
on column vectors transports coordinates **forwards** as does
`Matrix.permMatrixHom`. In contrast, `Equiv.Perm.permMatrix` uses
the inverse convention.

The declarations are exported to `Equiv` for dot notation.
-/

@[expose] public section
open Equiv Matrix
open scoped Matrix.Norms.L2Operator Kronecker

/-- Matrix of a bijection `m ≃ n`, transporting columns forwards. -/
def OAI.Analysis.PermutationMatrix.pmat {m n : Type*} [DecidableEq m]
    (R : Type*) [Zero R] [One R] (e : m ≃ n) : Matrix n m R :=
  e.symm.toPEquiv.toMatrix

namespace Equiv

export OAI.Analysis.PermutationMatrix (pmat)

end Equiv

namespace OAI.Analysis.PermutationMatrix

variable {R S m n k h : Type*} [DecidableEq m]

section

variable [Zero R] [One R]

lemma pmat_apply (e : m ≃ n) (i : n) (j : m) :
    e.pmat R i j = if e.symm i = j then 1 else 0 := by
  simp [pmat, eq_comm]

lemma pmat_apply' [DecidableEq n] (e : m ≃ n) (i : n) (j : m) :
    e.pmat R i j = if i = e j then 1 else 0 := by
  rw [pmat_apply]
  simp [e.symm_apply_eq]

@[simp] lemma pmat_refl : (Equiv.refl m).pmat R = 1 :=
  Matrix.permMatrix_refl

@[simp] lemma pmat_one : (1 : Perm m).pmat R = 1 := pmat_refl

@[simp] lemma pmat_transpose [DecidableEq n] (e : m ≃ n) :
    (e.pmat R)ᵀ = e.symm.pmat R := by
  rw [pmat, ← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm]
  rfl

end

section

variable [NonAssocSemiring R]

lemma pmat_mul [Fintype m] (e : m ≃ n) (A : Matrix m k R) :
    e.pmat R * A = A.submatrix e.symm id :=
  PEquiv.toMatrix_toPEquiv_mul _ _

lemma mul_pmat [Fintype n] (A : Matrix k n R) (e : m ≃ n) :
    A * e.pmat R = A.submatrix id e :=
  PEquiv.mul_toMatrix_toPEquiv _ _

lemma reindex_pmat [Fintype m] [Fintype h] [DecidableEq k]
    (e : m ≃ n) (f : h ≃ k) (A : Matrix m h R) :
    reindex e f A = e.pmat R * A * f.symm.pmat R := by
  rw [pmat_mul, mul_pmat]
  rfl

lemma pmat_mulVec [Fintype m] (e : m ≃ n) (v : m → R) :
    e.pmat R *ᵥ v = v ∘ e.symm :=
  PEquiv.toMatrix_toPEquiv_mulVec _ _

lemma pmat_trans [Fintype n] [DecidableEq n] (e : m ≃ n) (f : n ≃ k) :
    (e.trans f).pmat R = f.pmat R * e.pmat R := by
  rw [pmat_mul]
  ext
  rfl

lemma pmat_mul_perm [Fintype m] (e f : Perm m) :
    (e * f).pmat R = e.pmat R * f.pmat R :=
  pmat_trans _ _

@[simp] lemma pmat_mul_symm [Fintype m] [DecidableEq n] (e : m ≃ n) :
    e.pmat R * e.symm.pmat R = 1 := by rw [← pmat_trans]; simp

@[simp] lemma pmat_symm_mul [Fintype n] [DecidableEq n] (e : m ≃ n) :
    e.symm.pmat R * e.pmat R = 1 := pmat_mul_symm e.symm

lemma pmat_prodCongr [DecidableEq k] (e : m ≃ n) (f : k ≃ h) :
    (e.prodCongr f).pmat R = e.pmat R ⊗ₖ f.pmat R := by
  ext ⟨i, j⟩ ⟨a, b⟩
  by_cases him : e.symm i = a <;> simp [pmat_apply, Matrix.kroneckerMap_apply, him]

@[simp] lemma pmat_map [NonAssocSemiring S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (e : m ≃ n) (f : F) : (e.pmat R).map f = e.pmat S := by
  ext; simp [pmat_apply, apply_ite f]

@[simp] lemma pmat_conjTranspose [StarRing R] [DecidableEq n] (e : m ≃ n) :
    (e.pmat R)ᴴ = e.symm.pmat R := by
  rw [conjTranspose, pmat_transpose]
  ext
  simp [pmat_apply, apply_ite star]

end

@[simp] lemma det_pmat [CommRing R] [Fintype m] (e : Perm m) :
    (e.pmat R).det = Perm.sign e := by
  change ((e⁻¹).permMatrix R).det = _
  rw [det_permutation, Perm.sign_inv]

section

variable [RCLike R] [Fintype m] [Fintype n]

lemma norm_pmat_eq_norm_one (e : m ≃ n) :
    ‖e.pmat R‖ = ‖(1 : Matrix m m R)‖ := by
  rw [← Matrix.mul_one (e.pmat R), pmat_mul]
  exact l2_opNorm_submatrix_equiv e.symm (Equiv.refl _) _

lemma norm_pmat_le (e : m ≃ n) : ‖e.pmat R‖ ≤ 1 := by
  rw [norm_pmat_eq_norm_one]
  exact l2_opNorm_one_le

@[simp] lemma norm_pmat [Nonempty m] (e : m ≃ n) : ‖e.pmat R‖ = 1 := by
  rw [norm_pmat_eq_norm_one, norm_one]

end

end OAI.Analysis.PermutationMatrix

namespace Equiv

export OAI.Analysis.PermutationMatrix
  (pmat_apply pmat_apply' pmat_refl pmat_one pmat_transpose
    pmat_mul mul_pmat reindex_pmat pmat_mulVec pmat_trans
    pmat_mul_perm pmat_mul_symm pmat_symm_mul pmat_prodCongr pmat_map
    pmat_conjTranspose det_pmat norm_pmat_eq_norm_one norm_pmat_le norm_pmat)

end Equiv
