module

public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Module.Rat

/-!
# Integral dot products

For exponents `a` and log values `x` in an additive commutative group, `dot a x`
is the log value of a Laurent monomial. When `x` is a family of integer vectors,
the same pairing computes the degree of the monomial. The associativity identity
`dot_assoc` relates these two computations.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Graded.Cox

/-- Dot product of an integer vector with an additive-group-valued vector.
In particular the second vector may be matrix-shaped. -/
def dot {I G : Type*} [Fintype I] [AddCommGroup G] (a : I → ℤ) (x : I → G) : G :=
  ∑ i, a i • x i

open Classical in
/-- Unit vector (integral). -/
noncomputable def unit {I : Type*} (i : I) : I → ℤ := Pi.single i 1

variable {I I' G : Type*}

lemma unit_apply [DecidableEq I] (i j : I) : unit i j = if j = i then 1 else 0 := by
  unfold unit
  convert Pi.single_apply i (1 : ℤ) j using 2

lemma unit_self (i : I) : unit i i = 1 := by
  classical
  simp [unit_apply]

lemma unit_of_ne {i j : I} (h : j ≠ i) : unit i j = 0 := by
  classical
  simp [unit_apply, h]

lemma unit_nonneg (i : I) : 0 ≤ unit i := by
  classical
  intro j
  rw [unit_apply, Pi.zero_apply]
  split <;> simp

variable [Fintype I] [AddCommGroup G]

lemma zero_dot (x : I → G) : dot 0 x = 0 := by
  simp [dot]

lemma dot_zero (a : I → ℤ) : dot a (0 : I → G) = 0 := by
  simp [dot]

lemma add_dot (a b : I → ℤ) (x : I → G) :
    dot (a + b) x = dot a x + dot b x := by
  simp [dot, add_smul, Finset.sum_add_distrib]

lemma sub_dot (a b : I → ℤ) (x : I → G) :
    dot (a - b) x = dot a x - dot b x := by
  simp [dot, sub_smul, Finset.sum_sub_distrib]

lemma dot_add (a : I → ℤ) (x y : I → G) :
    dot a (x + y) = dot a x + dot a y := by
  simp [dot, smul_add, Finset.sum_add_distrib]

lemma dot_sub (a : I → ℤ) (x y : I → G) :
    dot a (x - y) = dot a x - dot a y := by
  simp [dot, smul_sub, Finset.sum_sub_distrib]

lemma smul_dot (n : ℤ) (a : I → ℤ) (x : I → G) :
    dot (n • a) x = n • dot a x := by
  simp only [dot, Pi.smul_apply, smul_assoc, Finset.smul_sum]

lemma dot_smul (a : I → ℤ) (n : ℤ) (x : I → G) :
    dot a (n • x) = n • dot a x := by
  simp only [dot, Pi.smul_apply, Finset.smul_sum, smul_comm n]

lemma dot_apply (a : I → ℤ) (x : I → I' → G) (i : I') :
    dot a x i = dot a (fun j => x j i) := by
  simp [dot, Finset.sum_apply]

lemma dot_comm (a b : I → ℤ) : dot a b = dot b a := by
  simp [dot, mul_comm]

lemma unit_dot (i : I) (x : I → G) : dot (unit i) x = x i := by
  classical
  simp [dot, unit_apply, ite_smul]

lemma dot_unit (a : I → ℤ) (i : I) : dot a (unit i) = a i := by
  rw [dot_comm, unit_dot]

lemma dot_units (a : I → ℤ) : dot a unit = a := by
  classical
  ext i
  rw [dot_apply]
  simp [dot, unit_apply]

lemma map_dot {G' F : Type*} [AddCommGroup G'] [FunLike F G G'] [AddMonoidHomClass F G G']
    (f : F) (a : I → ℤ) (x : I → G) : f (dot a x) = dot a (fun i => f (x i)) := by
  simp [dot]

/-- Pairing with fixed entries in an additive commutative group is additive in the exponents. -/
def dotHom (x : I → G) : (I → ℤ) →+ G where
  toFun a := dot a x
  map_zero' := zero_dot x
  map_add' a b := add_dot a b x

lemma dot_assoc [Fintype I'] (a : I → ℤ) (b : I → I' → ℤ) (x : I' → G) :
    dot (dot a b) x = dot a (fun i => dot (b i) x) :=
  map_dot (dotHom x) a b

lemma dot_sum_type [Fintype I'] (a : I ⊕ I' → ℤ) (x : I ⊕ I' → G) :
    dot a x = dot (fun i => a (.inl i)) (fun i => x (.inl i))
      + dot (fun i => a (.inr i)) (fun i => x (.inr i)) :=
  Fintype.sum_sum_type _

lemma dot_congr {a : I → ℤ} {x y : I → G} (h : ∀ i, a i ≠ 0 → x i = y i) :
    dot a x = dot a y := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases ha : a i = 0
  · simp [ha]
  · rw [h i ha]

variable [PartialOrder G] [IsOrderedAddMonoid G]

lemma dot_mono {a : I → ℤ} (ha : 0 ≤ a) {x y : I → G} (h : x ≤ y) :
    dot a x ≤ dot a y :=
  Finset.sum_le_sum fun i _ => zsmul_le_zsmul_right (ha i) (h i)

lemma dot_nonneg {a : I → ℤ} (ha : 0 ≤ a) {x : I → G} (hx : 0 ≤ x) : 0 ≤ dot a x := by
  rw [← dot_zero a]
  exact dot_mono ha hx

end OAI.AlgebraicGeometry.Resolution.Graded.Cox
