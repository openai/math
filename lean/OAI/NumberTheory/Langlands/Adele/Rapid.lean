module

public import OAI.NumberTheory.Langlands.HeightDefs

/-!
# Decay on vector adèles
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Adele

variable {F : Type} [Field F] [NumberField F] {ι : Type}

/-- Rapid decay in adelic vector height. Intended for finite `ι`. -/
def Rapid (Φ : (ι → Adele F) → ℂ) : Prop :=
  ∀ d : ℕ, ∃ C, 0 < C ∧ ∀ x, ‖Φ x‖ * vecHeight x ^ d ≤ C

end OAI.NumberTheory.Langlands.Adele
