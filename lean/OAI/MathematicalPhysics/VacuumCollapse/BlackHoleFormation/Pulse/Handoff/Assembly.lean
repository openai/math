module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.HandoffConversion
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADM.EchoProof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Scan
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Complete

/-!
# Handoff proof provider

Here we assemble the handoff. Inputs include spatial continuation
(`Spatial.API`), the AP/physical dictionary, and AP-to-metric
estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

namespace Pulse.Handoff
open SmoothBranching

public theorem courier [Spatial.API] [Conversion] [ADM.EchoAPI]
    [AP.PhysicalAPI] [CurvatureAPI] :
    CourierAPI :=
  Complete.extend smooth

end Pulse.Handoff

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Pulse.Handoff.courier
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
