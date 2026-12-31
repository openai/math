module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitSyntax
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.BusHardware

-- internal

/-!
# Bus hardware

See Bus.1–2.

Definition separately so that `layout` can depend on it without
depending on its verification.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

/-- Sublayout wired with inputs for the memory cuts, outputs for replacing
them and for driving the actuator sender. -/
def busLayout [Epoch] : ℋ Fifth.Layout := /-impl-/
  Fifth.Bus.hardware

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
