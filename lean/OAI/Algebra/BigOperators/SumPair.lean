module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Induction for summing a pair -/

namespace OAI.Algebra

namespace BigOperators

/-- Lift a binary relation through two sums at once (e.g., a function
and its price). Compare `Finset.sum_induction`. -/
public theorem sum_induction₂ {M N ι : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (R : M → N → Prop) (hz : R 0 0)
    (ha : ∀ {a b x y}, R a x → R b y → R (a + b) (x + y))
    {f : ι → M} {g : ι → N} {s : Finset ι}
    (h : ∀ i ∈ s, R (f i) (g i)) : R (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hz
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact ha h.1 (ih h.2)

end BigOperators

end OAI.Algebra
