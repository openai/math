module

public import OAI.NumberTheory.Langlands.Blocks.Blocks
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Matrix blocks
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace OAI.NumberTheory.Langlands.Blocks

variable {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
variable {R : Type}

/-- Matrix slice in block row `i`, block column `j`. -/
def slice (A : Matrix (Fin n) (Fin n) R) (i j : ι) :
    Matrix (Fin (s.size i)) (Fin (s.size j)) R :=
  A.submatrix (s.coord i) (s.coord j)

lemma slice_apply (A : Matrix (Fin n) (Fin n) R) (i j : ι)
    (x : Fin (s.size i)) (y : Fin (s.size j)) :
    s.slice A i j x y = A (s.coord i x) (s.coord j y) := rfl

lemma ext_slice {A B : Matrix (Fin n) (Fin n) R} (h : ∀ i j, s.slice A i j = s.slice B i j) :
    A = B := by
  ext a b
  obtain ⟨i,x,rfl⟩ := s.exists_coord a
  obtain ⟨j,y,rfl⟩ := s.exists_coord b
  rw [← s.slice_apply A, ← s.slice_apply B, h]

@[simp]
lemma slice_transpose (A : Matrix (Fin n) (Fin n) R) (i j : ι) :
    s.slice Aᵀ i j = (s.slice A j i)ᵀ := rfl

/-- Assembly of a matrix from its slices. -/
def ofSlices (A : ∀ i j, Matrix (Fin (s.size i)) (Fin (s.size j)) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun a b =>
    A (s.equiv.symm a).1 (s.equiv.symm b).1 (s.equiv.symm a).2 (s.equiv.symm b).2

@[simp]
lemma slice_ofSlices (A : ∀ i j, Matrix (Fin (s.size i)) (Fin (s.size j)) R) (i j : ι) :
    s.slice (s.ofSlices A) i j = A i j := by
  ext
  rw [slice_apply, ofSlices, Matrix.of_apply, equiv_symm_coord, equiv_symm_coord]

@[simp]
lemma ofSlices_slice (A : Matrix (Fin n) (Fin n) R) :
    s.ofSlices (s.slice A) = A :=
  s.ext_slice fun _ _ => s.slice_ofSlices ..

variable [CommRing R] {A B : Matrix (Fin n) (Fin n) R}

@[simp]
lemma slice_zero (i j : ι) : s.slice (0 : Matrix (Fin n) (Fin n) R) i j = 0 := rfl

@[simp]
lemma slice_add (i j : ι) : s.slice (A + B) i j = s.slice A i j + s.slice B i j := rfl

@[simp]
lemma slice_one (i : ι) : s.slice (1 : Matrix (Fin n) (Fin n) R) i i = 1 :=
  Matrix.submatrix_one _ (s.coord_injective i)

lemma slice_one_of_ne {i j : ι} (h : i ≠ j) : s.slice (1 : Matrix (Fin n) (Fin n) R) i j = 0 := by
  ext x y
  exact Matrix.one_apply_ne (s.coord_ne_of_ne h x y)

lemma slice_mul (A B : Matrix (Fin n) (Fin n) R) (i j : ι) :
    s.slice (A * B) i j = ∑ k, s.slice A i k * s.slice B k j := by
  ext x y
  rw [slice_apply, Matrix.mul_apply, s.sum_coord, Matrix.sum_apply]
  rfl

lemma blockTriangular_iff :
    A.BlockTriangular s.idx ↔ ∀ i j, j < i → s.slice A i j = 0 := by
  constructor
  · intro h i j hij
    ext x y
    rw [slice_apply]
    exact h (by rw [idx_coord, idx_coord]; exact hij)
  · intro h a b hab
    obtain ⟨i,x,rfl⟩ := s.exists_coord a
    obtain ⟨j,y,rfl⟩ := s.exists_coord b
    rw [idx_coord, idx_coord] at hab
    rw [← s.slice_apply A, h i j hab]
    rfl

lemma slice_mul_self (hA : A.BlockTriangular s.idx) (hB : B.BlockTriangular s.idx) (i : ι) :
    s.slice (A * B) i i = s.slice A i i * s.slice B i i := by
  rw [slice_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  intro j _ h
  rcases lt_or_gt_of_ne h with h | h
  · rw [s.blockTriangular_iff.mp hA i j h, Matrix.zero_mul]
  · rw [s.blockTriangular_iff.mp hB j i h, Matrix.mul_zero]

lemma det_eq_prod (hA : A.BlockTriangular s.idx) :
    A.det = ∏ i, (s.slice A i i).det := by
  rw [hA.det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  let e : Fin (s.size i) ≃ {a // s.idx a = i} :=
    Equiv.ofBijective (fun x => ⟨s.coord i x, s.idx_coord ..⟩) (by
      refine ⟨fun _ _ h => s.coord_injective i (congr_arg Subtype.val h), ?_⟩
      intro a
      obtain ⟨x,hx⟩ := (s.idx_eq_iff a.1 i).mp a.2
      exact ⟨x, Subtype.ext hx⟩)
  exact (Matrix.det_submatrix_equiv_self e (A.toSquareBlock s.idx i)).symm

/-- Block diagonal matrix. -/
def blockDiagonal (d : ∀ i, Matrix (Fin (s.size i)) (Fin (s.size i)) R) :
    Matrix (Fin n) (Fin n) R :=
  (Matrix.blockDiagonal' d).submatrix s.equiv.symm s.equiv.symm

variable (d : ∀ i, Matrix (Fin (s.size i)) (Fin (s.size i)) R)

@[simp]
lemma slice_blockDiagonal (i : ι) :
    s.slice (s.blockDiagonal d) i i = d i := by
  ext
  rw [slice_apply, blockDiagonal, Matrix.submatrix_apply, equiv_symm_coord, equiv_symm_coord,
    Matrix.blockDiagonal'_apply_eq]

lemma slice_blockDiagonal_of_ne {i j : ι} (h : i ≠ j) :
    s.slice (s.blockDiagonal d) i j = 0 := by
  ext
  rw [slice_apply, blockDiagonal, Matrix.submatrix_apply, equiv_symm_coord, equiv_symm_coord,
    Matrix.blockDiagonal'_apply_ne _ _ _ h, Matrix.zero_apply]

@[simp]
lemma blockDiagonal_one : s.blockDiagonal (R := R) 1 = 1 := by
  refine s.ext_slice fun i j => ?_
  by_cases h : i = j
  · subst j
    rw [slice_blockDiagonal, slice_one, Pi.one_apply]
  · rw [s.slice_blockDiagonal_of_ne _ h, s.slice_one_of_ne h]

lemma slice_mul_blockDiagonal (A : Matrix (Fin n) (Fin n) R) (i j : ι) :
    s.slice (A * s.blockDiagonal d) i j = s.slice A i j * d j := by
  rw [slice_mul, Finset.sum_eq_single_of_mem j (Finset.mem_univ _), slice_blockDiagonal]
  intro k _ h
  rw [s.slice_blockDiagonal_of_ne _ h, Matrix.mul_zero]

lemma slice_blockDiagonal_mul (A : Matrix (Fin n) (Fin n) R) (i j : ι) :
    s.slice (s.blockDiagonal d * A) i j = d i * s.slice A i j := by
  rw [slice_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), slice_blockDiagonal]
  intro k _ h
  rw [s.slice_blockDiagonal_of_ne _ h.symm, Matrix.zero_mul]

lemma blockDiagonal_mul (d' : ∀ i, Matrix (Fin (s.size i)) (Fin (s.size i)) R) :
    s.blockDiagonal (d * d') = s.blockDiagonal d * s.blockDiagonal d' := by
  refine s.ext_slice fun i j => ?_
  rw [slice_blockDiagonal_mul]
  by_cases h : i = j
  · subst j
    rw [slice_blockDiagonal, slice_blockDiagonal, Pi.mul_apply]
  · rw [s.slice_blockDiagonal_of_ne _ h, s.slice_blockDiagonal_of_ne _ h, Matrix.mul_zero]

end OAI.NumberTheory.Langlands.Blocks
