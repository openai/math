module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Sizes in the zoom field

More elementary lemmas for the existing sup norm `Cart.size`
(zero in empty dimension). Including a few vector and matrix estimates,
primarily over K itself.

Throughout, assume `[Zoom] [GenericTheory]`.
For the most basic lemmas see `Integration.Generic.API`, e.g.
`Cart.size_nonneg`, `Cart.size_add_le`, `Cart.size_neg`, `Cart.size_zero`,
`Cart.size_smul`, `Cart.size_k`, `Cart.size_le_iff`, `Cart.price_size`,
`Cart.high_size`, `Cart.lifts_size`.

Here we extend the infrastructure. For example:
* `size_prod`: size on a product is the max.
* `size_pi_le`: a bound on a vector in terms of components.
* `size_mulVec_le`: bound after applying a matrix.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ

set_option autoImplicit false

public section

noncomputable section

open Cart
open scoped Matrix

variable [Zoom] [GenericTheory]
variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {r : K} {m n : Type}

theorem size_pos {x : A} : 0 < size x ↔ x ≠ 0 :=
  (size_nonneg x).lt_iff_ne'.trans (not_congr size_eq_zero)

theorem size_sub_le (x y : A) : size (x - y) ≤ size x + size y := by
  rw [sub_eq_add_neg]
  exact (size_add_le x (-y)).trans_eq (by rw [size_neg])

theorem size_sub_rev (x y : A) : size (x - y) = size (y - x) := by
  rw [← neg_sub y x, size_neg]

theorem size_sub_le_size_sub_add_size_sub (x y z : A) :
    size (x - z) ≤ size (x - y) + size (y - z) := by
  simpa only [sub_add_sub_cancel] using size_add_le (x-y) (y-z)

theorem size_le_size_sub_add (x y : A) : size x ≤ size (x - y) + size y := by
  simpa only [sub_add_cancel] using size_add_le (x-y) y

theorem size_sub_size_le (x y : A) : size x - size y ≤ size (x - y) :=
  sub_le_iff_le_add.mpr (size_le_size_sub_add x y)

theorem abs_size_sub_size_le (x y : A) : |size x - size y| ≤ size (x - y) :=
  abs_sub_le_iff.mpr ⟨size_sub_size_le x y, (size_sub_size_le y x).trans_eq (size_sub_rev ..)⟩

theorem size_mul (x y : K) : size (x * y) = size x * size y := by
  rw [size_k, size_k, size_k, abs_mul]

theorem size_sum_le {ι : Type*} (s : Finset ι) (f : ι → A) :
    size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, size_zero]
  | insert i s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (size_add_le ..).trans (add_le_add le_rfl ih)

theorem size_sum_le_of_le {ι : Type*} {s : Finset ι} {f : ι → A}
    (h : ∀ i ∈ s, size (f i) ≤ r) :
    size (∑ i ∈ s, f i) ≤ s.card * r := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (size_sum_le s f).trans (Finset.sum_le_sum h)

/-! ## Shapes -/

theorem size_fst_le (x : A × B) : size x.1 ≤ size x :=
  size_le_iff.mpr ⟨size_nonneg _, fun i => by
    have h := abs_coord_le_size x (Sum.inl i)
    exact h⟩

theorem size_snd_le (x : A × B) : size x.2 ≤ size x :=
  size_le_iff.mpr ⟨size_nonneg _, fun i => by
    have h := abs_coord_le_size x (Sum.inr i)
    exact h⟩

theorem size_prod_le {x : A × B} (h : size x.1 ≤ r) (h' : size x.2 ≤ r) :
    size x ≤ r := by
  refine size_le_iff.mpr ⟨(size_nonneg _).trans h, ?_⟩
  rintro (i | j)
  · exact (abs_coord_le_size x.1 i).trans h
  · exact (abs_coord_le_size x.2 j).trans h'

theorem size_prod (x : A × B) : size x = max (size x.1) (size x.2) :=
  le_antisymm (size_prod_le (le_max_left ..) (le_max_right ..))
    (max_le (size_fst_le _) (size_snd_le _))

section Pi
variable {F : m → Type} [Finite m]
  [∀ i, AddCommGroup (F i)] [∀ i, Module K (F i)]
  [∀ i, Prices (F i)] [∀ i, Arcs (F i)] [∀ i, Cart (F i)]

theorem size_apply_le (x : ∀ i, F i) (i : m) : size (x i) ≤ size x :=
  size_le_iff.mpr ⟨size_nonneg _, fun j => by
    have h := abs_coord_le_size x (show (i : m) × Index (F i) from ⟨i, j⟩)
    exact h⟩

theorem size_pi_le {x : ∀ i, F i} (hr : 0 ≤ r) (h : ∀ i, size (x i) ≤ r) :
    size x ≤ r :=
  size_le_iff.mpr ⟨hr, fun i => (abs_coord_le_size (x i.1) i.2).trans (h _)⟩

theorem size_pi_le_iff [Nonempty m] {x : ∀ i, F i} :
    size x ≤ r ↔ ∀ i, size (x i) ≤ r :=
  ⟨fun h i => (size_apply_le x i).trans h,
    fun h => size_pi_le ((size_nonneg _).trans (h (Classical.arbitrary _))) h⟩

theorem size_single [DecidableEq m] (i : m) (a : F i) :
    size (Pi.single i a) = size a := by
  apply le_antisymm
  · apply size_pi_le (size_nonneg _)
    intro j
    by_cases hj : j = i
    · subst j
      exact (congrArg size (Pi.single_eq_same i a)).le
    · rw [Pi.single_eq_of_ne hj, size_zero]
      exact size_nonneg _
  · simpa only [Pi.single_eq_same] using size_apply_le (Pi.single i a) i

theorem abs_apply_le_size (x : m → K) (i : m) : |x i| ≤ size x :=
  (size_k _).symm.trans_le (size_apply_le x i)

theorem size_vector_le {x : m → K} (hr : 0 ≤ r) (h : ∀ i, |x i| ≤ r) :
    size x ≤ r :=
  size_pi_le hr fun i => (size_k _).trans_le (h i)

theorem size_vector_le_iff [Nonempty m] {x : m → K} :
    size x ≤ r ↔ ∀ i, |x i| ≤ r := by
  rw [size_pi_le_iff]
  simp only [size_k]

end Pi

theorem size_coord (x : A) : size (coord x) = size x :=
  le_antisymm (size_vector_le (size_nonneg _) (abs_coord_le_size _))
    (size_le_iff.mpr ⟨size_nonneg _, abs_apply_le_size _⟩)

theorem size_coord_symm (x : Index A → K) : size (coord.symm x) = size x := by
  rw [← size_coord, LinearEquiv.apply_symm_apply]

section

variable [Finite m] [Finite n]

theorem size_row_le (x : Matrix m n A) (i : m) : size (x i) ≤ size x :=
  size_apply_le (fun j => x j) i

theorem size_entry_le (x : Matrix m n A) (i : m) (j : n) :
    size (x i j) ≤ size x :=
  (size_apply_le (x i) j).trans (size_row_le x i)

theorem size_matrix_le {x : Matrix m n A} (hr : 0 ≤ r) (h : ∀ i j, size (x i j) ≤ r) :
    size x ≤ r :=
  size_pi_le (x := fun i => x i) hr fun i => size_pi_le hr (h i)

theorem size_matrix_le_iff [Nonempty m] [Nonempty n] {x : Matrix m n A} :
    size x ≤ r ↔ ∀ i j, size (x i j) ≤ r :=
  ⟨fun h _ _ => (size_entry_le ..).trans h,
    fun h => size_matrix_le ((size_nonneg _).trans
      (h (Classical.arbitrary _) (Classical.arbitrary _))) h⟩

theorem size_transpose (x : Matrix m n A) : size xᵀ = size x :=
  le_antisymm (size_matrix_le (size_nonneg _) fun i j => size_entry_le x j i)
    (size_matrix_le (size_nonneg _) fun i j => size_entry_le xᵀ j i)

theorem size_col_le (x : Matrix m n A) (j : n) : size (fun i => x i j) ≤ size x :=
  (size_row_le xᵀ j).trans_eq (size_transpose x)

theorem abs_entry_le_size (x : Matrix m n K) (i : m) (j : n) :
    |x i j| ≤ size x :=
  (size_k _).symm.trans_le (size_entry_le x i j)

theorem size_matrixK_le {x : Matrix m n K} (hr : 0 ≤ r) (h : ∀ i j, |x i j| ≤ r) :
    size x ≤ r :=
  size_matrix_le hr fun i j => (size_k _).trans_le (h i j)

theorem size_matrixK_le_iff [Nonempty m] [Nonempty n] {x : Matrix m n K} :
    size x ≤ r ↔ ∀ i j, |x i j| ≤ r := by
  rw [size_matrix_le_iff]
  simp only [size_k]

end

theorem size_kc (z : KC) : size z = max |z.re| |z.im| := by
  have hf := abs_coord_le_size z false
  have ht := abs_coord_le_size z true
  apply le_antisymm _ (max_le hf ht)
  apply size_le_iff.mpr
  refine ⟨(abs_nonneg _).trans (le_max_left ..), ?_⟩
  rintro (_|_)
  · exact le_max_left ..
  · exact le_max_right ..

/-! ## Products -/

variable [Fintype n]

theorem abs_dotProduct_le_of_le {x y : n → K} {p q : K}
    (hx : size x ≤ p) (hy : size y ≤ q) :
    |x ⬝ᵥ y| ≤ Fintype.card n * (p * q) := by
  rw [← size_k]
  exact size_sum_le_of_le fun i _ => (size_mul ..).trans_le
    (mul_le_mul ((size_apply_le x i).trans hx) ((size_apply_le y i).trans hy)
      (size_nonneg _) ((size_nonneg _).trans hx))

theorem abs_dotProduct_le (x y : n → K) :
    |x ⬝ᵥ y| ≤ Fintype.card n * (size x * size y) :=
  abs_dotProduct_le_of_le le_rfl le_rfl

variable [Finite m] {l : Type} [Finite l] {p q : K}

theorem size_mulVec_le_of_le {M : Matrix m n K} {x : n → K}
    (hM : size M ≤ p) (hx : size x ≤ q) :
    size (M *ᵥ x) ≤ Fintype.card n * (p * q) :=
  size_vector_le
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ((size_nonneg _).trans hM)
      ((size_nonneg _).trans hx)))
    fun i => abs_dotProduct_le_of_le ((size_row_le M i).trans hM) hx

theorem size_mulVec_le (M : Matrix m n K) (x : n → K) :
    size (M *ᵥ x) ≤ Fintype.card n * (size M * size x) :=
  size_mulVec_le_of_le le_rfl le_rfl

theorem size_vecMul_le_of_le {M : Matrix n m K} {x : n → K}
    (hx : size x ≤ p) (hM : size M ≤ q) :
    size (x ᵥ* M) ≤ Fintype.card n * (p * q) :=
  size_vector_le
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ((size_nonneg _).trans hx)
      ((size_nonneg _).trans hM)))
    fun j => abs_dotProduct_le_of_le hx ((size_col_le M j).trans hM)

theorem size_vecMul_le (x : n → K) (M : Matrix n m K) :
    size (x ᵥ* M) ≤ Fintype.card n * (size x * size M) :=
  size_vecMul_le_of_le le_rfl le_rfl

theorem size_matMul_le_of_le {M : Matrix m n K} {N : Matrix n l K}
    (hM : size M ≤ p) (hN : size N ≤ q) :
    size (M * N) ≤ Fintype.card n * (p * q) :=
  size_matrixK_le
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ((size_nonneg _).trans hM)
      ((size_nonneg _).trans hN)))
    fun i j => abs_dotProduct_le_of_le ((size_row_le M i).trans hM) ((size_col_le N j).trans hN)

theorem size_matMul_le (M : Matrix m n K) (N : Matrix n l K) :
    size (M * N) ≤ Fintype.card n * (size M * size N) :=
  size_matMul_le_of_le le_rfl le_rfl

/-! ## Estimated inverse -/

variable [DecidableEq n] {M P : Matrix n n K}

theorem unit_of_approx_inverse (h : Fintype.card n * size (1 - P * M) < 1) :
    IsUnit M.det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y e
  have g := size_mulVec_le (1 - P * M) (x - y)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_sub M, e, sub_self, Matrix.mulVec_zero, sub_zero, ← mul_assoc] at g
  by_contra hn
  exact (mul_lt_of_lt_one_left (size_pos.mpr (sub_ne_zero.mpr hn)) h).not_ge g

/-- Sup (entrywise) norm estimate from an approximate inverse. -/
theorem size_inv_le (h : Fintype.card n * size (1 - P * M) < 1) :
    size M⁻¹ ≤ size P / (1 - Fintype.card n * size (1 - P * M)) := by
  have g := size_matMul_le (1 - P * M) M⁻¹
  rw [sub_mul, one_mul, mul_assoc, Matrix.mul_nonsing_inv _ (unit_of_approx_inverse h),
    mul_one, ← mul_assoc] at g
  rw [le_div_iff₀' (sub_pos.mpr h), sub_mul, one_mul, sub_le_iff_le_add']
  exact (size_le_size_sub_add M⁻¹ P).trans (add_le_add g le_rfl)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ
