module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryMailRule -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInstalledSeat -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneKnob

/-!
# The gate jet columns (Thread.3)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

/-- Profile encoding the gate reading knobs via periodic station response. -/
def readMail [Epoch] [Cur] : ReadKnob → Source.Profile := /-impl-/
  sorter (fun a => (seat a.val).x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
