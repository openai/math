import OAI.Geometry.ExoticSphere.Annulus.ParallelCores
import OAI.Geometry.ExoticSphere.PageResolution.SurfaceActions

/-!
The checkerboard decomposition selects the two boundary pages from the annular family.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Pages

def checkerboardPages :
    PageFamily CategoryTheory.BigradedDG.perfectHulls Excision.phaseLift.phased :=
  PageResolution.PageFamily.pageCategories Annulus.ParallelCores.pageFamily

namespace Checkerboard

abbrev threeCuffPage :
    PageResolution.PageSummands CategoryTheory.BigradedDG.perfectHulls Excision.phaseLift.phased
      2 :=
  Annulus.ParallelCores.pageFamily (PageResolution.holes_short .three)

abbrev fourCuffPage :
    PageResolution.PageSummands CategoryTheory.BigradedDG.perfectHulls Excision.phaseLift.phased
      3 :=
  Annulus.ParallelCores.pageFamily (PageResolution.holes_short .four)

/-- Transport and slab adjunction on page powers. -/
theorem slab_duality {n : ℕ} (br : Manifold.PlanarMulticurve.OneToThree n) :
    PageResolution.GeometricStacking Excision.phaseLift.phased Excision.bandAdjunctions.cylinderOps
      n :=
  Annulus.ParallelCores.diagrams.geometricStacking br (Annulus.BandDuality.dualityLaws
      (F := Annulus.MixedDiagrams.diagramActions) Excision.phaseLift
      Annulus.ParallelCores.diagrams.operations Excision.bandAdjunctions)

end Checkerboard
end Pages

end

end OAI.Geometry.ExoticSphere
