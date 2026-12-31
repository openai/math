module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP.ModelProof
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP.SpinProof
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP.ConversionProof

/-! Providers: linear Kerr AP model, spin pulse, and conormal AP metric estimates. -/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false
public section

namespace BlackHoleFormation.Assembly.Main
open Pulse.AP.KP in
attribute [scoped instance] modelTheory spinTheory conversion
end BlackHoleFormation.Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse
