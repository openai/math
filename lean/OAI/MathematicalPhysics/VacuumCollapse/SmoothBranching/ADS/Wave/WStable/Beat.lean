module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Book

/-!
# Matching speeds

Go between the external rate interface of the long reversal and the
concrete optical frequency scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false

public section

open Ultra WGeo Years

class Beat [Request] [Design] [Scene] [Book] [GaugeUp] [Pace] : Prop where
  eq : Ev (sigma = pulse)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
