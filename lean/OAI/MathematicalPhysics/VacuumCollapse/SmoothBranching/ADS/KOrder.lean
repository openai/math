module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBasePrice

/-!
# Order shortcuts in K

Open scoped `ADS.KOrder` as an optional speedup for type class
search in arithmetic, e.g. positivity and monotonicity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KOrder

set_option autoImplicit false

public section

open ZoomCalc

variable [Zoom]

local macro "quick " t:term : command =>
  `(scoped instance (priority := 1050) : $t := by infer_instance)

quick AddLeftMono K
quick AddRightMono K
quick AddLeftStrictMono K
quick AddRightStrictMono K
quick CharZero K
quick ZeroLEOneClass K
quick IsOrderedAddMonoid K
quick ExistsAddOfLE K
quick PosMulMono K
quick MulPosMono K
quick PosMulReflectLT K
quick MulPosReflectLT K
quick PosMulStrictMono K
quick MulPosStrictMono K
quick PosMulReflectLE K
quick MulPosReflectLE K

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KOrder
