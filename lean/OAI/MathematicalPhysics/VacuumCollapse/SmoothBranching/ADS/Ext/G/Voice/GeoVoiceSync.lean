module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoVoice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.TraceInput

/-!
# Body and comparison fill
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Voice

set_option autoImplicit false

public section

open Wave Wave.Pr

variable [Request] [Design] [Block] [Loom] [Dress] [Voice] [TraceData]

class Sync : Prop where
  fill : TraceData.fill = Voice.fill
  rate : TraceData.rate = chart.rate
  spin : TraceData.spin = chart.spin

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Voice
