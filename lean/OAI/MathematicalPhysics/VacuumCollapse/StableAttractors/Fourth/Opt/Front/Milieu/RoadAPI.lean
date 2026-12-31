module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Milieu.Road
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Milieu.MilieuBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI

-- internal

/-!
# Milieu fronts (EOpt.2)

Application of the tail-front construction (`MilieuFlow`, `MilieuFront`,
`MilieuBase`) to the Epoch parameters. Use the climate from station and
rim estimates; for the interface see `Road`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Milieu

set_option autoImplicit false

public section
noncomputable section
open scoped Dominance Price

/-- In a generic epoch one can build straight tail fronts. -/
theorem writings : Usually (Climate ∧ ∃ W : Writer, W.OK) := /-impl-/ by
  refine Usually.mono (ladder.and (Ep.rims.and Ep.rates_good)) ?_
  rintro _ ⟨lad, r, g⟩
  have c : Climate := by
    refine ⟨g.pos, fun i => ?_, r.widthLarge, r.widthMag, ?_⟩
    · have h : |Wedge.αs Ep.rates i - Ep.α| < Ep.α ^ 3 := g.near i
      constructor <;> price only [abs_lt.mp h]
    · simp only [light, ↓reduceIte]
      dominance only
  exact ⟨c, writer, writes⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Milieu
