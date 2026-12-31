module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClocks
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryDistrict -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWinds

-- internal

/-!
# Printing epoch times
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

/-- Printing vertex time, distinguished by early (false) and late (true). -/
def printTime [Epoch] : ℋ (Bool → ℝ) := /-impl-/
  fun late =>
    let w := Classical.epsilon fun w =>
      ∃ p, Passage.Print stationI station.wideZoom design p w
    if late then w + cluster ^ 2 else w

/-- Corresponding early-print time in the i-th epoch. -/
@[expose] def earlyTime [Epoch] [Cur] (i : ℤ) : ℝ :=
  printTime false + mark i

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
