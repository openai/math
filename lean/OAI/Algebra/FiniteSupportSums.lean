module

public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Interchanging sums of finite support

If only finitely many rows are nonzero and each row has finite support,
the two iterated sums agree.
-/
public section

namespace OAI.Algebra

open Function

variable {α β R : Type*} [AddCommMonoid R]

lemma exists_of_finsum_ne_zero {f : α → R} (h : ∑ᶠ i, f i ≠ 0) : ∃ i, f i ≠ 0 := by
  contrapose! h
  exact finsum_eq_zero_of_forall_eq_zero h

/-- Swap nested `∑ᶠ` when only finitely many rows of the function have nonzero entries
and each row has finite support. -/
lemma finsum_comm_of_finite_rows {f : α → β → R} {s : Set α} (hs : s.Finite)
    (hrow : ∀ i j, f i j ≠ 0 → i ∈ s) (hf : ∀ i, (support (f i)).Finite) :
    ∑ᶠ i, ∑ᶠ j, f i j = ∑ᶠ j, ∑ᶠ i, f i j := by
  have h : support (fun i => ∑ᶠ j, f i j) ⊆ ↑hs.toFinset := by
    intro i hi
    obtain ⟨j, hj⟩ := exists_of_finsum_ne_zero hi
    exact hs.mem_toFinset.mpr (hrow _ _ hj)
  rw [finsum_eq_sum_of_support_subset _ h, sum_finsum_comm _ _ (fun i _ => hf i)]
  refine finsum_congr fun j => Eq.symm (finsum_eq_sum_of_support_subset _ ?_)
  exact fun _ hi => hs.mem_toFinset.mpr (hrow _ j hi)

end OAI.Algebra
