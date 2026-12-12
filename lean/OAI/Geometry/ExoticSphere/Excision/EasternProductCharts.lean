import OAI.Geometry.ExoticSphere.Decomposition.PolygonCaps
import OAI.Geometry.Manifold.Collars.PrismUnions

/-!
The eastern pieces use product charts pinched along their equators.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Excision
open Decomposition

def easternProductCharts : Skein.EnhancedSewing.EastCharts Caps.decomposition :=
  Caps.decomposition.eastCharts .basic .basic

end Excision

end

end OAI.Geometry.ExoticSphere
