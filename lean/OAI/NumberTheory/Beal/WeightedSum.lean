module

public import OAI.NumberTheory.Beal.Weighted

/-!
Finset version of product formula helper `total_resPrime`.
Cf. also `OAI.NumberTheory.Beal.NeutralSubstitution.LocalBoxes` for analogous gauge lemmas.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Weighted
open Function OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem Total.eq_sum {f : FinPlace K → ℝ} {c : ℝ} (hf : Total f c)
    (s : Finset (FinPlace K)) (hs : ∀ v ∉ s, f v = 0) :
    c = ∑ v ∈ s, v.place.weight * f v := by
  rw [← hf.eq]
  exact finsum_eq_sum_of_support_subset _ (fun v hv =>
    by_contra fun h => hv (by simp [hs v h]))

theorem finite_preimage (s : Finset Nat.Primes) :
    {v : FinPlace K | v.resPrime ∈ s}.Finite :=
  -- as in Neutral.LocalBoxes
  s.finite_toSet.preimage' fun p _ =>
    (FinPlace.finite_resPrime K p.val).subset fun _ h => congrArg Subtype.val h

variable (K) in
/-- Finite places over s. -/
def overPrimes (s : Finset Nat.Primes) : Finset (FinPlace K) :=
  (finite_preimage s).toFinset

@[simp] theorem mem_overPrimes {s : Finset Nat.Primes} {v : FinPlace K} :
    v ∈ overPrimes K s ↔ v.resPrime ∈ s :=
  Set.Finite.mem_toFinset _

variable (K) in
theorem sum_overPrimes (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ v ∈ overPrimes K s, v.place.weight * f v.resPrime = ∑ p ∈ s, f p := by
  let g := (s : Set Nat.Primes).indicator f
  have hg : support g ⊆ s := Set.support_indicator_subset ..
  have he := (total_resPrime K (s.finite_toSet.subset hg)).eq_sum (overPrimes K s)
    (fun v hv => Set.indicator_of_notMem (mt mem_overPrimes.mpr hv) _)
  rw [finsum_eq_sum_of_support_subset _ hg] at he
  refine Eq.trans ?_ (he.symm.trans ?_)
  · exact Finset.sum_congr rfl fun v hv =>
      congrArg _ (Set.indicator_of_mem (mem_overPrimes.mp hv) _).symm
  · exact Finset.sum_congr rfl fun p hp => Set.indicator_of_mem hp _

end OAI.NumberTheory.Beal.Weighted
