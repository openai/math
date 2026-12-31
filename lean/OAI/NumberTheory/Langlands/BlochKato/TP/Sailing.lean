module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.CoreRotor

/-!
# Coefficient hypotheses for a RAMPA trial
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {K : Type} [Group K] [TopologicalSpace K]
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]

/-- The rotor is sound and its compact coefficients are seen at level `ℓ`. -/
structure Sailing (rot : Rotor K p J) (ℓ : LieQuotient K) : Prop where
  sound : rot.Sound
  lesser : rot.Lesser ℓ

end OAI.NumberTheory.Langlands.BlochKato.TP
