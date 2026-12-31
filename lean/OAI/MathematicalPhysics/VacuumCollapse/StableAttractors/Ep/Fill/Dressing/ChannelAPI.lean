module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Channel

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.XStitch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthXBandLine -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorMarkers -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.AtlasAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCalibrationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeWorkshopAPI

-- internal

/-!
# Genericity of channel background

Collect background data of `Bedrock` and `Channel` from previous
constructions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing

set_option autoImplicit false

open StableAttractors.Extensions
open scoped Tactic.Generic

open ER Kit Ribbon

public theorem tide : Usually Tide := /-impl-/ by
  generic e =>
    have bounds : StationBounds := demand% station_bounds
    have : Bed := ⟨bounds, demand% markersX, demand% station_period,
      demand% station_good, demand% station_cvg, demand% stitch⟩
    obtain ⟨_, a⟩ := demand% Kit.atlas
    refine ⟨demand% workshop, demand% calibration, demand% xArc, fun s => ?_⟩
    obtain ⟨_, g⟩ := StationBounds.wide_regular s
    evt [a, g]
    intro l hl t
    have r := (a.lens hl).trace s
    have d := (g.flows t t (r.ne t)).hasDerivAt
    simp only [r.flow] at d
    exact (hasDerivAt_id t).xcons d.fst_val

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing
