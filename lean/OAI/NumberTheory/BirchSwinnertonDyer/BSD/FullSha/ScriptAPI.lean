module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Inscription
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Raw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Assembly

/-!
# From raw seed to inscription
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open P2 Obs Filter

theorem inscription (X : Surface) :
    ∃ S₀, ∀ (S : Finset Nat.Primes), S₀ ⊆ S → ∀ C E,
      ∀ᶠ k in huge, ∀ᶠ s in k.life, ∀ p ℓ,
        Seed.Params X S s p ℓ →
        Seed.Raw X S C E s p ℓ → Nonempty (Inscription s p X.K) := by
  exact inscriptionImpl X

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
