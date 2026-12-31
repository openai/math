module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeSteering
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeSteering -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Spool -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeDirect -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillMarkDamp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWindEpoch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# Availability of the steering environment
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic

-- begin internal

theorem Wheel.usually : Usually Wheel := by
  generic[14] ep =>
    have f : Forward := demand% slowForward
    exact {
      sb := demand% station_bounds
      good := demand% station_good
      fg := demand% flatStation_good
      ready' := demand% ready
      winds := demand% station_winds
      flatPeriod := demand% flatStation_period
      rg := demand% rates_good
      vs := demand% station_rates
      period := demand% station_period
      ladder := demand% StableAttractors.ladder
      forward := f
      slow := f.plain.good (demand% rims)
      damp := demand% mark_damp
      coercive := demand% flat_coercive }

-- end internal

public theorem steering : Usually Steering := /-impl-/ Wheel.usually

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
