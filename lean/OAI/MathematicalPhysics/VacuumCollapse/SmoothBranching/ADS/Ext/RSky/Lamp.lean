module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Story

/-!
# Supplying the bridge grazing parameters

Vocabulary. The data is supplied in real and zoomed forms. It's used
for positive-numbered years of the main compact iteration; this also
includes use in year zero, when looking ahead to year one.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false

public section

open Ultra ZoomCalc

class Lamp [Request] [Design] [Forecast] [Block] where
  raw (world : UIdx) (y : Almanac ℝ) (v : ℝ) : Relay.Grazing ℝ
  k [Zoom] (world : Hy UIdx) (y : Slip) (v : K) : Relay.Grazing K

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
