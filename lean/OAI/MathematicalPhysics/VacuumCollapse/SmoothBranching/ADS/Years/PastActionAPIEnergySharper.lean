module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.APIBounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPIBoot

/-!
# Temporal-to-spatial recovery

Sharp temporal bounds, on a classical solution, give an improvement
of the full Sobolev part of the bootstrap estimate. This includes
the continuation from the end of sharp temporal bounds through the
padding interval. Compare ADS `ydegree` (improving the classical
bootstrap).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years

set_option autoImplicit false

@[expose] public section

open Ultra

class SharperPhysical [Request] [Design] [Scene] [Pace] [Dial] [Fleet] [Vessel] : Prop where
  improve [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Primed] :
    Ev (Escape.Sharper phV) → Ev (Escape.Cheaper phV)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years
