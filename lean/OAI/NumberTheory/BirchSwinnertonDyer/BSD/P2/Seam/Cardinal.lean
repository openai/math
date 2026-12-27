module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.CardinalDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.CardinalCore

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Common P1

namespace Seam

theorem exists_cardinal_normalized (F : Level) (r : Irr F.G) (v T : ℝ) (left : Bool) :
    ∃ p : Seam, 0 ≤ p ∧ p.AtLevel F ∧ (∀ z, p z ≠ 0 → if left then z.t < T else T < z.t) ∧
      p.IsCardinalNormalized F r v ∧ p.energy = mult r v := by
  exact exists_cardinal_normalized_core F r v T left

theorem exists_cardinal (F : Level) (r : Irr F.G) (v T : ℝ) (left : Bool) :
    ∃ p : Seam, 0 ≤ p ∧ p.AtLevel F ∧ (∀ z, p z ≠ 0 → if left then z.t < T else T < z.t) ∧
      p.IsCardinal F r v ∧ p.energy = mult r v := by
  obtain ⟨p, h₁, h₂, h₃, h₄, h₅⟩ := exists_cardinal_normalized F r v T left
  exact ⟨p, h₁, h₂, h₃, h₄.isCardinal, h₅⟩

end Seam
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
