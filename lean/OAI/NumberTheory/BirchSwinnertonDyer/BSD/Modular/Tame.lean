module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationLocal

/-!
# Wild inertia and a generator modulo wild: definitions

See `TameAPI` for lemmas.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

abbrev Wq (q : Nat.Primes) : Subgroup (Gq q) := localWild ℚ_[q]

variable {q : Nat.Primes}

/-- Generator of inertia modulo wild: together with wild,
generates all inertia as closed subgroup. -/
structure IsTameGen (τ : Gq q) : Prop where
  mem : τ ∈ Iq q
  le : ∀ (S : Subgroup (Gq q)), IsClosed (S : Set (Gq q)) →
    τ ∈ S → Wq q ≤ S → Iq q ≤ S

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
