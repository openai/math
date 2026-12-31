module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEra

/-!
# Wall-pole clearance

ADS `rgeo`: polar-cap pencils have strong clearance from
each of the wall layers. Although their angular projections can line up
(the heading coincidence analyzed also in `Prism`), even there, the
radial slopes are separated.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole

set_option autoImplicit false

public section

open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]

class Mixed : Prop where
  yes [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.Mixed .wall .pole

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole
