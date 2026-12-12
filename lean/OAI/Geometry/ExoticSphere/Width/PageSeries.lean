import OAI.Geometry.ExoticSphere.Excision.EasternProductCharts
import OAI.Geometry.ExoticSphere.Sweep.Sliding
import OAI.Geometry.ExoticSphere.Width.EquatorialStrips

/-!
Construct graded page series from the sweeping operators on the handle strips.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Width
namespace PageSeries

def sweepHypotheses : SweepHypotheses Excision.phaseLift :=
  ⟨Sweep.bareSweep, Sweep.sweepData.lifts_products Excision.Phase.orbitAndCompression,
      Sweep.Sliding.bare_slides⟩

end PageSeries

open PageSeries in
def pageSeries : PageRows Excision.phaseLift.phased Excision.easternProductCharts :=
  pageRows stripPlacements sweepHypotheses

end Width

end

end OAI.Geometry.ExoticSphere
