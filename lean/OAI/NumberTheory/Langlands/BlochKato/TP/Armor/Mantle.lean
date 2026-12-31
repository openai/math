module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Tint
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Fee
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tack

/-!
# A supply predicate for the envelope construction (Armor A1)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
variable {p : ℕ} [Fact p.Prime]

/-- Availability of ordinary movement on all Sash edges, at thickness
price `C` (linear precision growth at the coefficient prime). -/
def Mantle {I : Type} (ρ : AbsGal ℚ → Matrix I I ℤ_[p]) (S : Finset (Place ℚ)) (C : ℝ)
    (F : ℕ → Fabric R (Paint K)) : Prop :=
  ∀ (m : ℕ) {x y : ℕ}, x ≠ y → ∀ {e : Seam K} {l h b : ℝ}, e.Sash l h b →
    ∀ {g : Pin}, Fee p m S C e b g →
      ∃ f : Matrix I I ((F m).Op (F m) {seam x y e} (tack K x g)), Tinted m ρ f
