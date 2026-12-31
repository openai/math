module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Hit

/-!
# Positive-wind data needed for Armor
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

variable {K : Type} {p : ℕ} [Fact p.Prime]
variable {D : Finset (Place ℚ)}
variable {L J : Type} [Fintype L] [DecidableEq L] [DecidableEq J]
    {R : Rotor K p (L × J)} {W : Wind J}

/-- Positive winds at all Frobenius conjugates off D. -/
def Chime (R : Rotor K p (L × J)) (W : Wind J) (D : Finset (Place ℚ)) : Prop :=
  ∀ q : Nat.Primes, (Wind.place q).toPlace ∉ D →
    ∀ g, W.PAt R q (g * (Wind.place q).aFrob * g⁻¹)
