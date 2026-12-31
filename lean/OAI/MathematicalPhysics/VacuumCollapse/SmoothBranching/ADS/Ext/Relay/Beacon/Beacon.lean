module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Morn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Menu

/-!
# Relay: screen for the opening

For preparing the pilot in the exterior construction
(ADS ggeo). A stationary metric is to be opened
in an outer band; this is a choice of where.

In connection with constructing pencils: roughly,
an envelope of some outer strokes, smoothed and lowered
a little (a radial height field on directions, to be added
to radius three).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra ZoomCalc AxK

/-- Screen and its raw lift. -/
class Beacon [Request] [Design] [Forecast] [Block] where
  heightR : Hy (V 3 → ℝ)
  height : KV 3 → K
  good : Harbor.CrownHeight heightR height

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
