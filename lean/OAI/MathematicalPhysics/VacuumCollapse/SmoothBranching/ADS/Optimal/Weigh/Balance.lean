module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Weigh.Heart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Fold

/-!
# Slice coercivity

Closing the proof of `WeighAPI` with the algebraic reflection
lemma at the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Weigh

set_option autoImplicit false

public section

section

open Action

theorem finishAPI
    [Request] [Design] [Scene] [SecMetric]
    [Adapter.SplitAPI] [GeoExterior] [Soft.Geo.Atlas] [KV.TractorAPI] [EdgeAPI]
    [PairingAPI] [GeoCart] [EulerLagrangeAPI] [StillAPI] [TT.Theory]
    [Soft.Compass] [Soft.Duet] [ReflectionAPI] [CovarianceAPI] :
    WeighAPI :=
  Weigh.finish (Weigh.crossing (fun _ _ h f t => Fold.turnW_fixed h f t))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Optimal.Weigh.finishAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Weigh
