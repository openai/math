module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEra

/-!
# Era receipt from the pole layer

Paying also for the polar year laws and duets.
This is where we owe year comparisons under drift,
and separation between staves.

Interface file to decouple the geometry and assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole

set_option autoImplicit false

@[expose] public section

open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]

class Pair : Prop where
  years [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.pole.Years
  duets [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.pole.Duets

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole
