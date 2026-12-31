module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Morn

/-!
# Representative of the AF mass
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Iris

set_option autoImplicit false

public section

open Ultra ZoomCalc

class Mass [Request] [Design] [Block] [Iris] where
  value : Hy ℝ
  reads : Reads mass value

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Iris
