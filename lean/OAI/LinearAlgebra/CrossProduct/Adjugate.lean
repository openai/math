module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import OAI.Combinatorics.Fin.SmallCardinal
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Matrix algebra and cross products

Shared between Base and Scales. Over a commutative ring unless otherwise indicated.

* Outer products, adjugates and volume preservation
* 3-by-3 cyclic formulas and the cross product
* Dual frames; infinitesimal action of matrices on area and volume forms
* Axial vectors for skew matrices

The basic matrix operations belong to `OAI.Analysis.VectorCalculus`. More specialized
cross-product algebra has its own CrossMatrix namespace.

For applications to NSA differential calculus see Piola.
-/

open OAI.Combinatorics.Fin

namespace OAI.LinearAlgebra

@[expose] public noncomputable section

namespace CrossProduct

open Matrix

/-! ## General dimensions -/

lemma outer_mulVec {m n R : Type*} [Fintype n] [CommSemiring R] (u : m → R) (v w : n → R) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [vecMulVec_mulVec]
  exact op_smul_eq_smul _ _

/-! ## Three-dimensional vector identities -/

variable {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R)

/-- Cyclic formula. -/
lemma adjugate_entry (i j : Fin 3) :
    A.adjugate i j =
      A (j + 1) (i + 1) * A (j + 2) (i + 2) - A (j + 1) (i + 2) * A (j + 2) (i + 1) := by
  rw [adjugate_fin_three]
  cases i using cases_fin_three <;> cases j using cases_fin_three <;> simp <;> ring

namespace CrossMatrix

lemma cross_product_apply (x y : Fin 3 → R) (i : Fin 3) :
    (x ⨯₃ y) i = x (i + 1) * y (i + 2) - x (i + 2) * y (i + 1) := by
  cases i using cases_fin_three <;> rfl

lemma adjugate_eq_cross (i : Fin 3) :
    A.adjugate i = Aᵀ (i + 1) ⨯₃ Aᵀ (i + 2) := by
  ext j
  rw [cross_product_apply, adjugate_entry, mul_comm (A (j + 1) (i + 2))]
  rfl

lemma cross_mulVec (v η : Fin 3 → R) :
    (A *ᵥ v) ⨯₃ (A *ᵥ η) = Aᵀ.adjugate *ᵥ (v ⨯₃ η) := by
  symm
  funext i
  rw [mulVec, adjugate_eq_cross, transpose_transpose, cross_dot_cross,
    mul_comm (_ ⬝ᵥ η), cross_product_apply]
  rfl

end CrossMatrix

lemma det_add_three :
    (1 + A).det - 1 = A.trace + A.adjugate.trace + A.det := by
  simp [det_fin_three, adjugate_fin_three, trace_fin_three]
  ring

section
variable (u v w : Fin 3 → R)

lemma transpose_cross_pair :
    Aᵀ *ᵥ ((A *ᵥ u) ⨯₃ (A *ᵥ v)) = A.det • (u ⨯₃ v) := by
  rw [CrossMatrix.cross_mulVec, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, det_transpose]

/-- Scalar triple product after applying a matrix. -/
lemma mulVec_triple :
    (A *ᵥ u) ⬝ᵥ (A *ᵥ v) ⨯₃ (A *ᵥ w) = (u ⬝ᵥ v ⨯₃ w) * A.det := by
  rw [← vecMul_transpose A u, ← dotProduct_mulVec, transpose_cross_pair, dotProduct_smul,
    smul_eq_mul, mul_comm]

/-! ## Duality and trace -/

namespace CrossMatrix

/-- Coordinate expression in the cross-product frame dual (up to scalar)
to the original frame. No division, so also works for degenerate frames. -/
lemma dual_frame (x a b c : Fin 3 → R) :
    (a ⬝ᵥ b ⨯₃ c) • x =
      (x ⬝ᵥ a) • (b ⨯₃ c) + (x ⬝ᵥ b) • (c ⨯₃ a) + (x ⬝ᵥ c) • (a ⨯₃ b) := by
  rw [add_assoc, ← sub_eq_iff_eq_add', ← cross_cross_eq_smul_sub_smul',
    cross_cross_eq_smul_sub_smul' x b, map_sub, map_smul, map_smul,
    ← cross_anticomm c a, smul_neg, sub_neg_eq_add, dotProduct_comm b x, add_comm]

/-- Coordinate expression in the original frame. -/
lemma frame (x a b c : Fin 3 → R) :
    (a ⬝ᵥ b ⨯₃ c) • x =
      (x ⬝ᵥ b ⨯₃ c) • a + (x ⬝ᵥ c ⨯₃ a) • b + (x ⬝ᵥ a ⨯₃ b) • c := by
  refine dotProduct_eq _ _ fun y => ?_
  rw [smul_dotProduct, ← dotProduct_smul, dual_frame y]
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    dotProduct_comm y]
  rw [mul_comm (a ⬝ᵥ y), mul_comm (b ⬝ᵥ y), mul_comm (c ⬝ᵥ y)]

/-- Infinitesimal version of `mulVec_triple`. -/
lemma triple_trace :
    (A *ᵥ u) ⬝ᵥ v ⨯₃ w + (A *ᵥ v) ⬝ᵥ w ⨯₃ u + (A *ᵥ w) ⬝ᵥ u ⨯₃ v =
      A.trace * (u ⬝ᵥ v ⨯₃ w) := by
  -- Compare the summands using the dual frame formula on each row.
  unfold dotProduct trace
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, mul_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => congrFun (dual_frame (A i) u v w).symm i

lemma cross_trace :
    (A *ᵥ u) ⨯₃ v + u ⨯₃ (A *ᵥ v) =
      A.trace • (u ⨯₃ v) - Aᵀ *ᵥ (u ⨯₃ v) := by
  refine dotProduct_eq _ _ fun w => ?_
  rw [dotProduct_comm _ w, dotProduct_comm _ w,
    dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_mulVec, vecMul_transpose,
    triple_product_permutation w, ← triple_product_permutation _ w u, eq_sub_iff_add_eq,
    triple_trace, triple_product_permutation w, smul_eq_mul]

lemma adjugate_one_add :
    (1 + A).adjugate = 1 + (A.trace • 1 - A) + A.adjugate := by
  apply Matrix.ext_row
  intro i
  let e := (1 : Matrix (Fin 3) (Fin 3) R)
  have ce (B : Matrix (Fin 3) (Fin 3) R) (j) : Bᵀ j = B *ᵥ e j := by
    change _ = (B * eᵀ)ᵀ j
    rw [transpose_one, Matrix.mul_one]
  have cr : e (i + 1) ⨯₃ e (i + 2) = e i := by
    simpa [e] using (adjugate_eq_cross e i).symm
  change (1 + A).adjugate i = e i + (A.trace • e i - A i) + A.adjugate i
  rw [adjugate_eq_cross, adjugate_eq_cross, transpose_add, transpose_one]
  change (e (i + 1) + Aᵀ _) ⨯₃ (e (i + 2) + Aᵀ _) = _
  rw [ce, ce]
  simp only [map_add, LinearMap.add_apply, cr]
  -- Two mixed terms from expanding the cross product.
  have h := cross_trace A (e (i + 1)) (e (i + 2))
  rw [cr, ← ce Aᵀ, transpose_transpose] at h
  rw [← h]
  abel

end CrossMatrix
end

/-! ## Axial vectors

`crossHat w` is the matrix for cross product with `w` (on the left).
`axial A` extracts the vector for the skew difference, `A - Aᵀ`.
-/

namespace CrossMatrix

section
/-- Matrix for cross product with p. -/
def crossHat (p : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j => if j = i then 0 else if j = i + 1 then -p (i + 2) else p (i + 1)

lemma crossHat_mulVec (p v : Fin 3 → R) : crossHat p *ᵥ v = p ⨯₃ v := by
  ext i
  rw [cross_product_apply, mulVec, dotProduct, ← Equiv.sum_comp (Equiv.addLeft i),
    Fin.sum_univ_three]
  simp [crossHat, sub_eq_add_neg, add_comm]

lemma crossHat_apply (p : Fin 3 → R) (i j : Fin 3) :
    crossHat p i j = (p ⨯₃ Pi.single j 1) i := by
  rw [← crossHat_mulVec]
  simp

/-- `crossHat` as a linear map. -/
def crossHatLinear :
    (Fin 3 → R) →ₗ[R] Matrix (Fin 3) (Fin 3) R where
  toFun := crossHat
  map_add' p q := by
    ext
    rw [Matrix.add_apply, crossHat_apply, crossHat_apply, crossHat_apply, map_add]
    rfl
  map_smul' c p := by
    ext
    rw [Matrix.smul_apply, crossHat_apply, crossHat_apply, map_smul]
    rfl

lemma crossHat_zero : crossHat (0 : Fin 3 → R) = 0 :=
  crossHatLinear.map_zero

lemma crossHat_sub (p q : Fin 3 → R) : crossHat (p - q) = crossHat p - crossHat q :=
  crossHatLinear.map_sub p q

lemma crossHat_cycle (w : Fin 3 → R) (i : Fin 3) :
    crossHat w (i + 2) (i + 1) = w i := by
  cases i using cases_fin_three <;> rfl

lemma crossHat_injective : Function.Injective (crossHat (R := R)) :=
  Function.LeftInverse.injective (g := fun A i => A (i + 2) (i + 1))
    (fun w => funext (crossHat_cycle w))

lemma crossHat_block {w : Fin 3 → R} (hw : w 2 = 0) {i j : Fin 3} (hi : i ≠ 2) (hj : j ≠ 2) :
    crossHat w i j = 0 := by
  have cases2 : ∀ i : Fin 3, i ≠ 2 → i = 0 ∨ i = 1 := by decide
  rcases cases2 _ hi with rfl | rfl <;> rcases cases2 _ hj with rfl | rfl
  · rfl
  · exact neg_eq_zero.mpr hw
  · exact hw
  · rfl

/-- Vector corresponding to `A - Aᵀ` as a cross-product matrix. -/
def axial (A : Matrix (Fin 3) (Fin 3) R) : Fin 3 → R :=
  ![A 2 1 - A 1 2, A 0 2 - A 2 0, A 1 0 - A 0 1]

variable (B : Matrix (Fin 3) (Fin 3) R)

lemma axial_apply (i : Fin 3) : axial A i = A (i + 2) (i + 1) - A (i + 1) (i + 2) := by
  cases i using cases_fin_three <;> rfl

lemma axial_linear : IsLinearMap R (axial (R := R)) where
  map_add A B := by
    funext i
    simp only [Pi.add_apply, axial_apply, Matrix.add_apply]
    exact add_sub_add_comm ..
  map_smul c A := by
    funext i
    simp only [Pi.smul_apply, axial_apply, Matrix.smul_apply, smul_sub]

lemma axial_vecMulVec (a b : Fin 3 → R) : axial (vecMulVec a b) = b ⨯₃ a := by
  rw [cross_apply]
  simp [axial, vecMulVec, mul_comm]

lemma crossHat_axial : crossHat (axial A) = A - Aᵀ := by
  ext i j
  cases i using cases_fin_three <;> cases j using cases_fin_three <;> first
    | rfl
    | exact neg_sub ..
    | exact (sub_self _).symm

lemma axial_eq_zero : axial A = 0 ↔ A.IsSymm := by
  rw [← crossHat_injective.eq_iff, crossHat_axial, crossHat_zero, sub_eq_zero, eq_comm]
  rfl

lemma axial_zero : axial (0 : Matrix (Fin 3) (Fin 3) R) = 0 :=
  axial_linear.map_zero

lemma axial_add : axial (A + B) = axial A + axial B :=
  axial_linear.map_add ..

lemma axial_sub : axial (A - B) = axial A - axial B :=
  axial_linear.map_sub ..

lemma axial_smul (a : R) : axial (a • A) = a • axial A :=
  axial_linear.map_smul ..

lemma cross_axial (v : Fin 3 → R) : axial A ⨯₃ v = (A - Aᵀ) *ᵥ v := by
  rw [← crossHat_mulVec, crossHat_axial]

lemma axial_mul_eq (F V : Matrix (Fin 3) (Fin 3) R) {b : Fin 3 → R}
    (h : ∀ v, (Fᵀ * V - Vᵀ * F) *ᵥ v = b ⨯₃ v) :
    axial (Fᵀ * V) = b := by
  apply crossHat_injective
  rw [crossHat_axial, transpose_mul, transpose_transpose]
  refine Matrix.ext_of_mulVec_single fun _ => ?_
  rw [crossHat_mulVec, h]

lemma axial_surjective : Function.Surjective (axial (R := R)) := by
  intro w
  refine ⟨!![0, 0, w 1; w 2, 0, 0; 0, w 0, 0], ?_⟩
  funext i
  cases i using cases_fin_three <;> exact sub_zero _

lemma transpose_crossHat (p : Fin 3 → R) : (crossHat p)ᵀ = -crossHat p := by
  obtain ⟨A, rfl⟩ := axial_surjective p
  rw [crossHat_axial, transpose_sub, transpose_transpose, neg_sub]

lemma dot_cross_axial (v w : Fin 3 → R) :
    (v ⨯₃ w) ⬝ᵥ axial A = w ⬝ᵥ (A *ᵥ v) - v ⬝ᵥ (A *ᵥ w) := by
  rw [dotProduct_comm, ← triple_product_permutation, cross_axial, sub_mulVec, dotProduct_sub,
    dotProduct_mulVec w Aᵀ, vecMul_transpose, dotProduct_comm (A *ᵥ w)]

/-- Action on two-forms. -/
lemma axial_pull :
    axial (Aᵀ * B * A) = A.adjugate *ᵥ axial B := by
  rw [Matrix.mul_assoc]
  funext i
  rw [axial_apply]
  change _ = A.adjugate i ⬝ᵥ axial B
  rw [adjugate_eq_cross, dot_cross_axial]
  rfl

end

section
variable {K : Type*} [Field K] {v w : Fin 3 → K}

lemma exists_smul_of_cross_zero (hv : v ≠ 0) (h : v ⨯₃ w = 0) :
    ∃ c : K, c • v = w := by
  rwa [← not_forall_not, ← LinearIndependent.pair_iff' hv,
    ← crossProduct_ne_zero_iff_linearIndependent, not_not]

lemma triple_tangent (v x y z : Fin 3 → K) (hv : v ≠ 0)
    (hx : v ⬝ᵥ x = 0) (hy : v ⬝ᵥ y = 0) (hz : v ⬝ᵥ z = 0) :
    x ⬝ᵥ y ⨯₃ z = 0 := by
  have h : v ⨯₃ (y ⨯₃ z) = 0 := by
    rw [cross_cross_eq_smul_sub_smul', dotProduct_comm y, hy, hz]
    simp
  obtain ⟨c, e⟩ := exists_smul_of_cross_zero hv h
  rw [← e, dotProduct_comm, smul_dotProduct, hx, smul_zero]

variable [CharZero K] {A : Matrix (Fin 3) (Fin 3) K}

lemma exists_crossHat (h : Aᵀ = -A) : ∃ b, A = crossHat b := by
  refine ⟨axial ((1 / 2 : K) • A), ?_⟩
  rw [crossHat_axial, transpose_smul, h, smul_neg, sub_neg_eq_add,
    ← add_smul, add_halves, one_smul]

lemma exists_crossHat_smul (h : Aᵀ = -A) (hv : v ≠ 0) (h0 : A *ᵥ v = 0) :
    ∃ c : K, A = crossHat (c • v) := by
  obtain ⟨b, rfl⟩ := exists_crossHat h
  have : v ⨯₃ b = 0 := by rw [← cross_anticomm, ← crossHat_mulVec, h0, neg_zero]
  obtain ⟨c, rfl⟩ := exists_smul_of_cross_zero hv this
  exact ⟨c, rfl⟩

end

end CrossMatrix

end CrossProduct

end

end OAI.LinearAlgebra
