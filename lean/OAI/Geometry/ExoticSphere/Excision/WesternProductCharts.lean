import OAI.Geometry.ExoticSphere.Decomposition.CompressedPages
import OAI.Geometry.Manifold.Collars.PrismUnions

/-!
The two western pieces use product charts at the equators specified by their collar widths.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Excision
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Decomposition.Western Decomposition.Compression

def westernProductCharts : Skein.EnhancedSewing.WestCharts Decomposition.compressedPages :=
  ⟨presentation.leftPrism.prism.parametrization Manifold.Collars.Prism.Width.basic.B,
      presentation.rightPrism.prism.parametrization Manifold.Collars.Prism.Width.basic.C⟩

end Excision

end

end OAI.Geometry.ExoticSphere
