module

public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
public import OAI.Analysis.MatrixNorm.BlockDiagonal
public import OAI.Analysis.PermutationMatrix

/-!
# Rectangular inverse pairs

Two matrices with opposite index types form an inverse pair when their
products in both orders are the appropriate identities. Such pairs compose
and act by linear equivalences. For square matrices they also give units.
-/

@[expose] public noncomputable section

namespace OAI.Analysis.MatrixNorm

open Matrix
open scoped Kronecker

variable {R S ι κ α β : Type*}

section
variable [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq β]

/-- The rectangular matrices `A`, `B` are mutually inverse. -/
structure InversePair [Semiring R] (A : Matrix ι κ R) (B : Matrix κ ι R) : Prop where
  right : A * B = 1
  left : B * A = 1

namespace InversePair

variable {A : Matrix ι κ R} {B : Matrix κ ι R}

section Semiring
variable [Semiring R]

lemma symm (h : InversePair A B) : InversePair B A where
  right := h.left
  left := h.right

lemma one : InversePair (1 : Matrix ι ι R) 1 where
  right := mul_one _
  left := mul_one _

lemma unique {C : Matrix κ ι R} (h : InversePair A B) (h' : InversePair A C) : B = C := by
  calc
    B = B * (A * C) := by rw [h'.right, Matrix.mul_one]
    _ = C := by rw [← Matrix.mul_assoc, h.left, Matrix.one_mul]

lemma card [InvariantBasisNumber R] (h : InversePair A B) :
    Fintype.card ι = Fintype.card κ :=
  square_of_invertible _ _ h.right h.left

lemma mul {C : Matrix κ α R} {D : Matrix α κ R}
    (h : InversePair A B) (h' : InversePair C D) :
    InversePair (A * C) (D * B) where
  right := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, h'.right, Matrix.one_mul, h.right]
  left := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, h.left, Matrix.one_mul, h'.left]

lemma map [Semiring S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (h : InversePair A B) (f : F) : InversePair (A.map f) (B.map f) where
  right := by rw [← Matrix.map_mul, h.right, Matrix.map_one _ (_root_.map_zero f) (_root_.map_one f)]
  left := by rw [← Matrix.map_mul, h.left, Matrix.map_one _ (_root_.map_zero f) (_root_.map_one f)]

lemma conjTranspose [StarRing R] (h : InversePair A B) :
    InversePair Aᴴ Bᴴ where
  right := by rw [← conjTranspose_mul, h.left, conjTranspose_one]
  left := by rw [← conjTranspose_mul, h.right, conjTranspose_one]

lemma pmat (e : ι ≃ κ) : InversePair (e.pmat R) (e.symm.pmat R) where
  right := e.pmat_mul_symm
  left := e.pmat_symm_mul

lemma submatrix (h : InversePair A B) (e : α ≃ ι) (f : β ≃ κ) :
    InversePair (A.submatrix e f) (B.submatrix f e) where
  right := by rw [submatrix_mul_equiv, h.right, submatrix_one_equiv]
  left := by rw [submatrix_mul_equiv, h.left, submatrix_one_equiv]

lemma reindex (h : InversePair A B) (e : ι ≃ α) (f : κ ≃ β) :
    InversePair (Matrix.reindex e f A) (Matrix.reindex f e B) :=
  h.submatrix e.symm f.symm

lemma diagonal {a b : ι → R} (hr : ∀ i, a i * b i = 1) (hl : ∀ i, b i * a i = 1) :
    InversePair (Matrix.diagonal a) (Matrix.diagonal b) where
  right := by simp only [diagonal_mul_diagonal, hr, diagonal_one]
  left := by simp only [diagonal_mul_diagonal, hl, diagonal_one]

lemma blockDiagonal {X : α → Matrix ι κ R} {Y : α → Matrix κ ι R}
    (h : ∀ i, InversePair (X i) (Y i)) :
    InversePair (Matrix.blockDiagonal X) (Matrix.blockDiagonal Y) where
  right := by
    rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (h i).right)
  left := by
    rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (h i).left)

lemma rowBlockDiagonal {X : α → Matrix ι κ R} {Y : α → Matrix κ ι R}
    (h : ∀ i, InversePair (X i) (Y i)) :
    InversePair (OAI.Analysis.MatrixNorm.rowBlockDiagonal X) (OAI.Analysis.MatrixNorm.rowBlockDiagonal Y) :=
  (blockDiagonal h).reindex _ _

lemma blockDiagonal' {m n : α → Type*}
    [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (m i)] [∀ i, DecidableEq (n i)]
    {X : ∀ i, Matrix (m i) (n i) R} {Y : ∀ i, Matrix (n i) (m i) R}
    (h : ∀ i, InversePair (X i) (Y i)) :
    InversePair (Matrix.blockDiagonal' X) (Matrix.blockDiagonal' Y) where
  right := by
    rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (h i).right)
  left := by
    rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (h i).left)

lemma fromBlocks {C : Matrix α β R} {D : Matrix β α R}
    (h : InversePair A B) (h' : InversePair C D) :
    InversePair (Matrix.fromBlocks A 0 0 C) (Matrix.fromBlocks B 0 0 D) where
  right := by simp [fromBlocks_multiply, h.right, h'.right]
  left := by simp [fromBlocks_multiply, h.left, h'.left]

lemma antiBlocks {C : Matrix α β R} {D : Matrix β α R}
    (h : InversePair A B) (h' : InversePair C D) :
    InversePair (Matrix.fromBlocks 0 A C 0) (Matrix.fromBlocks 0 D B 0) where
  right := by simp [fromBlocks_multiply, h.right, h'.right]
  left := by simp [fromBlocks_multiply, h.left, h'.left]

lemma bijective_mulVec (h : InversePair A B) : Function.Bijective A.mulVec :=
  let hr : Function.RightInverse B.mulVec A.mulVec :=
    fun x => by rw [mulVec_mulVec, h.right, one_mulVec]
  let hl : Function.LeftInverse B.mulVec A.mulVec :=
    fun x => by rw [mulVec_mulVec, h.left, one_mulVec]
  ⟨hl.injective, hr.surjective⟩

variable {X Y : Matrix ι ι R}

/-- Package a pair of inverse square matrices as a unit. -/
def toUnits (h : InversePair X Y) : (Matrix ι ι R)ˣ :=
  ⟨X, Y, h.right, h.left⟩

lemma units (u : (Matrix ι ι R)ˣ) : InversePair u.val (u⁻¹).val :=
  ⟨u.val_inv, u.inv_val⟩

lemma isUnit (h : InversePair X Y) : IsUnit X := h.toUnits.isUnit

lemma exists_iff : (∃ Y, InversePair X Y) ↔ IsUnit X := by
  refine ⟨fun ⟨_, h⟩ => h.isUnit, ?_⟩
  rintro ⟨u, rfl⟩
  exact ⟨_, units u⟩

lemma pow (h : InversePair X Y) (n : ℕ) : InversePair (X ^ n) (Y ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (one (R := R) (ι := ι))
  | succ n ih =>
    rw [pow_succ X, pow_succ' Y]
    exact ih.mul h

lemma of_right [IsStablyFiniteRing R] (h : X * Y = 1) : InversePair X Y :=
  ⟨h, _root_.mul_eq_one_comm.mp h⟩

lemma of_left [IsStablyFiniteRing R] (h : Y * X = 1) : InversePair X Y :=
  (of_right h).symm

end Semiring

section Ring
variable [Ring R]

lemma neg (h : InversePair A B) : InversePair (-A) (-B) where
  right := by simp [h.right]
  left := by simp [h.left]

lemma upper (X : Matrix ι κ R) :
    InversePair (Matrix.fromBlocks 1 X 0 1) (Matrix.fromBlocks 1 (-X) 0 1) where
  right := by simp [fromBlocks_multiply]
  left := by simp [fromBlocks_multiply]

lemma lower (X : Matrix κ ι R) :
    InversePair (Matrix.fromBlocks 1 0 X 1) (Matrix.fromBlocks 1 0 (-X) 1) where
  right := by simp [fromBlocks_multiply]
  left := by simp [fromBlocks_multiply]

end Ring

section CommSemiring
variable [CommSemiring R]

lemma transpose (h : InversePair A B) : InversePair Aᵀ Bᵀ where
  right := by rw [← transpose_mul, h.left, transpose_one]
  left := by rw [← transpose_mul, h.right, transpose_one]

lemma kronecker {C : Matrix α β R} {D : Matrix β α R}
    (h : InversePair A B) (h' : InversePair C D) : InversePair (A ⊗ₖ C) (B ⊗ₖ D) where
  right := by rw [← mul_kronecker_mul, h.right, h'.right, one_kronecker_one]
  left := by rw [← mul_kronecker_mul, h.left, h'.left, one_kronecker_one]

lemma smul {x y : R} (h : InversePair A B) (hxy : x * y = 1) :
    InversePair (x • A) (y • B) where
  right := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hxy, one_smul, h.right]
  left := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm, hxy, one_smul, h.left]

/-- Column-vector linear equivalence from mutually inverse matrices. -/
def linearEquiv (h : InversePair A B) : (κ → R) ≃ₗ[R] (ι → R) :=
  LinearEquiv.ofLinearMap A.mulVecLin B.mulVecLin
    (by rw [← mulVecLin_mul, h.right, mulVecLin_one])
    (by rw [← mulVecLin_mul, h.left, mulVecLin_one])

lemma linearEquiv_apply (h : InversePair A B) (x) :
    h.linearEquiv x = A *ᵥ x := rfl

lemma linearEquiv_symm_apply (h : InversePair A B) (x) :
    h.linearEquiv.symm x = B *ᵥ x := rfl

end CommSemiring

section CommRing
variable [CommRing R] {X Y : Matrix ι ι R}

lemma inv_eq (h : InversePair X Y) : X⁻¹ = Y :=
  Matrix.inv_eq_right_inv h.right

lemma of_isUnit (h : IsUnit X) : InversePair X X⁻¹ := by
  obtain ⟨B, h⟩ := exists_iff.mpr h
  rw [h.inv_eq]
  exact h

lemma of_det (h : IsUnit X.det) : InversePair X X⁻¹ :=
  of_isUnit ((isUnit_iff_isUnit_det _).mpr h)

end CommRing

end InversePair

end

/-- `InversePair` does not depend on the choice of `Fintype` or `DecidableEq` instances. -/
lemma InversePair.transfer [Semiring R] {A : Matrix ι κ R} {B : Matrix κ ι R}
    {u₁ u₂ : Fintype ι} {v₁ v₂ : Fintype κ}
    {r₁ r₂ : DecidableEq ι} {s₁ s₂ : DecidableEq κ}
    (h : @InversePair _ _ _ u₁ v₁ r₁ s₁ _ A B) :
    @InversePair _ _ _ u₂ v₂ r₂ s₂ _ A B := by
  rwa [Subsingleton.elim u₂ u₁, Subsingleton.elim v₂ v₁,
    Subsingleton.elim r₂ r₁, Subsingleton.elim s₂ s₁]

end OAI.Analysis.MatrixNorm
