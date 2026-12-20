module
public import OAI.NumberTheory.RankCircuits.Sharp.Tripods
public import OAI.NumberTheory.RankCircuits.Sharp.Batch
public import OAI.NumberTheory.RankCircuits.DeskTheory.Harvest

/-!
# Axial packet supply

The RankCircuits input used to get sharp unconfined packets.
`Harvest` will also be used to give each confined chamber a
matching lower bound for its height.
-/

@[expose] public section
noncomputable section

open Real NumberField OAI.NumberTheory.RankCircuits
open Sharp DeskTheory

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum

variable {K : Type} [Field K] [NumberField K]
variable {S : Scene}

/-- Can obtain axial packets with tags at an absolute rate `C`. -/
def Supply (P : Setup K S) (C : ℝ) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] [IsTotallyComplex F]
    (ι : F →+* K),
    ∃ w₀ : ℝ,
      ∀ (b : OAI.NumberTheory.RankCircuits.Band), b.b ≤ 2 * b.a → ∀ m : ℕ, 0 < m →
      ∀ w, w₀ ≤ w → ∀ B : Finset (𝓞 F), B.Nonempty →
        (∀ a ∈ B, ∀ σ : Arch F, ‖σ a‖ ≤ exp w) →
      ∀ g : ℝ, 1 ≤ g →
        ∃ x : Batch P F, x.Tagged ι b m ∧ (∀ a i, x.signal a i ∈ B) ∧
          log B.card - m*b.ell - Module.finrank ℚ F * m * exp (-g) ≤ x.e ∧
          x.h ≤ m*b.mu *
            (w + m * (2*rdLog F + C * log (2/b.ell)) + C * g^6 / b.ell)

def Supplied : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
      {S : Scene}, Tripods S → ∀ P : Setup K S, Laws P → Harvest P ∧ Supply P C

end OAI.NumberTheory.BSD.RADCOM.Rostrum
