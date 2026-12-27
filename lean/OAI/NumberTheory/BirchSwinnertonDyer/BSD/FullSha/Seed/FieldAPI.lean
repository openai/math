module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Raw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.FieldEnd.End

/-!
# Seed field data
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed
open Common P2 Filter

public theorem fields (X : Surface) (w N : ℕ) (hN : N ≠ 0) :
    ∀ᶠ S in atTop, ∀ ℓ ∉ S, ∀ C B : ℕ, ∃ E : ℕ,
      ∀ k : Knob, ∀ᶠ s in k.life, ∀ p, Params X S s p ℓ →
        (∃ x : X.A.Sha, addOrderOf x = ℓ.val ^ s.pow 102) →
          ∃ d : Atlas X p ℓ, ∃ r : Core d S s w N,
            Ordinary d S s r.F B → Toggle d s C → Nonempty (Raw X S C E s p ℓ) := by
  exact FieldEnd.fields X w N hN

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed
