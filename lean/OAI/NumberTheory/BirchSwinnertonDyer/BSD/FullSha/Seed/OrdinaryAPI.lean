module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Interface

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Ordinary.Finish

/-!
# Ordinary seed points
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed

open Filter
open Common P2

theorem ordinary (X : Surface) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ᶠ S in atTop, ∀ ℓ ∉ S, ∃ B : ℕ, ∀ (w : ℕ) (k : Knob),
      ∀ᶠ s in k.life, ∀ p, Params X S s p ℓ → ∀ (d : Atlas X p ℓ) (r : Core d S s w N),
        Ordinary d S s r.F B := by
  exact Ordinary.result X

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed
