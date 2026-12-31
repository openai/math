module

public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fintype.BigOperators

/-! Fiberwise sums. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

variable {I J K V : Type*} [AddCommMonoid V]

/-- Sum `x` over fibers of `f`. -/
def gather (f : I → J) (x : I → V) (j : J) : V :=
  ∑ᶠ i : {i // f i = j}, x i

variable {f : I → J} {x : I → V} {j : J}

theorem gather_congr {y : I → V} (h : ∀ i, f i = j → x i = y i) :
    gather f x j = gather f y j :=
  finsum_congr fun i => h _ i.property

theorem gather_zero (h : ∀ i, f i = j → x i = 0) : gather f x j = 0 :=
  (gather_congr (y := fun _ => 0) h).trans finsum_zero

theorem gather_single (i : I) (hi : f i = j)
    (h : ∀ k, f k = j → k ≠ i → x k = 0) : gather f x j = x i :=
  finsum_eq_single (fun k : {k // f k = j} => x k) ⟨i, hi⟩ fun k hk =>
    h k k.property fun e => hk (Subtype.ext e)

theorem gather_finsum (f : I → J) (x : I → V) (j : J) [DecidableEq J] :
    gather f x j = ∑ᶠ i, if f i = j then x i else 0 := by
  rw [gather, finsum_subtype_eq_finsum_cond]
  exact finsum_congr fun i => by by_cases h : f i = j <;> simp [h]

variable [Finite I] [Finite J]

theorem flip_finsum (x : I → J → V) : ∑ᶠ i, ∑ᶠ j, x i j = ∑ᶠ j, ∑ᶠ i, x i j := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  simp only [finsum_eq_sum_of_fintype]
  exact Finset.sum_comm

theorem finsum_gather (f : I → J) (x : J → I → V) :
    ∑ᶠ j, gather f (x j) j = ∑ᶠ i, x (f i) i := by
  classical
  simp_rw [gather_finsum]
  rw [flip_finsum]
  refine finsum_congr fun i => ?_
  rw [finsum_eq_single _ (f i), ite_eq_left rfl]
  exact fun j hj => ite_eq_right (Ne.symm hj)

theorem finsum_gather' (f : I → J) (x : I → V) :
    ∑ᶠ j, gather f x j = ∑ᶠ i, x i :=
  finsum_gather f (fun _ => x)

theorem finsum_prod (x : I × J → V) : ∑ᶠ i, x i = ∑ᶠ i, ∑ᶠ j, x (i, j) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_prod_type]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
