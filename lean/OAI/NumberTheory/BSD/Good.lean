module
public import OAI.NumberTheory.RankCircuits.EC.Atlas

/-!
# The fixed set of good primes
-/

@[expose] public section

namespace OAI.NumberTheory.BSD
open RankCircuits.EC Filter

/-- Good primes of the chosen short integral model. -/
def goodPrimes (E : Geo) : Set Nat.Primes := {p | E.Good p}

theorem goodPrimes_cofinite (E : Geo) : goodPrimes E ∈ cofinite := by
  -- Proof as in SF.cofinite_good (ShaFiniteness.Green.Height)
  change ∀ᶠ p in cofinite, E.Good p
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually
    ((Set.finite_Iic (5 + (4*E.a^3 + 27*E.b^2).natAbs)).eventually_cofinite_notMem)] with p hp
  change ¬ p.val ≤ _ at hp
  exact ⟨by omega, fun h => by have := Int.natAbs_le_of_dvd_ne_zero h E.disc; omega⟩

end OAI.NumberTheory.BSD
