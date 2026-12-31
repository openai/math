module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Delivery
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Gear

/-! # Providers for the pulse scri interfaces -/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false

@[expose] public section
namespace BlackHoleFormation.Assembly.Main
open Pulse.AP.Scri
attribute [scoped instance] readProvider mailProvider
end BlackHoleFormation.Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse
