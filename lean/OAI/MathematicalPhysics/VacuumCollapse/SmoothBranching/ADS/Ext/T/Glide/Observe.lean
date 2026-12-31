module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Writer

/-!
# Reading derivatives of the annulus chart

Extra guarantees on the raw chart, e.g. to use raw tests on its
Jacobian in environment conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false
public section

open Stage Ultra ZoomCalc

variable [Request] [Design] [Forecast] [Block]

class Early.Observe [Early] : Prop where
  chart : TameZ Early.ann.chart Early.annK.toSpine.band

class Observe [Script] : Prop where
  chart [Zoom] [Desk] [Desk.Compact] [Scenario] :
    TameZ Scenario.point.env.ann.chart Scenario.ann.toSpine.band

namespace Writer

class Disk.Observe [Ridge] [Loop] [Fleet] [Cap] [FinalDisk] [Play] [Writer.Disk] : Prop where
  chart (i) :
    TameZ (Disk.ann i).chart (Ann.shadow (Disk.ann i)).toSpine.band

end Writer

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide
