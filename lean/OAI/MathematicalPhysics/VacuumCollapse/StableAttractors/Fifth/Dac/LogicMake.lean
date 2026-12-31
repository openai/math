module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.LogicWorkspace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitSpec
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.LogicBlueprint

-- internal

/-!
# A DAC unit (Logic/DAC)

Static interface. Sealed block with one output, allocated inside the
specified region, per the generic circuit interface. This is hardware,
i.e. layout, optics and timings all decided before placement or tuning.
The choice of periodic solution (planting the data) can be delayed to the
very end.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac

set_option autoImplicit false

/-- Layout for one DAC; arguments are allocation region `r` and intended
output socket id. -/
def make [Epoch] : ℋ (Addr → Addr → Layout) := /-impl-/
  fun r id => (Blue.UnitPlan.mk r id).plan.layout

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac
