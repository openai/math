import OAI.Geometry.ExoticSphere.Excision.StackingDuality
import OAI.Geometry.ExoticSphere.PageResolution.GeometricStacking
import OAI.Geometry.Manifold.Collars.EndCompression

/-!
The cable supplies the rear boundary pairing for the three-holed page.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages.Cuffs
open Excision.ChamberOverlap PageEstimates PageResolution Skein.VacuumPlacement
  Manifold.Collars.InteriorCuts Skein.EnhancedSewing

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  (L : PageSummands H R 2)
    {r : CylinderOps} (w : GeometricStacking R r 2) (D : CategoryAction R .lifted)

include w D in
private lemma exists_cable_pairing :
    ∃ b : DiagonalSplitting L.page, Nonempty (RearComparison pantsEnds.splitCylinder b) :=
  rearComparison_exists D _ (dualityComparison L.page L.base D w.stackingRules w.back)

def cablePairing : DiagonalSplitting L.page :=
  (exists_cable_pairing L w D).choose

def cableIdentification : RearComparison pantsEnds.splitCylinder (cablePairing L w D) :=
  Classical.choice (exists_cable_pairing L w D).choose_spec

lemma exists_cable_span (c : Gluing) :
    ∃ (P : Skein.SeamAction.BoundaryPiece threeAnnuli)
      (S : Skein.SeamAction.Cutting P pantsEnds.eastPage),
      RealizesPairing (cablePairing L w D) (pairingFunctor R c S)
        (fun i =>
          chamberInclusion R (M := L.page.surface.cylinder) (.refl _) (generatorWire i)) :=
  ⟨_, pantsEnds.splitCylinder.separatingCut.span, (cableIdentification L w D).begins D c L.base⟩

end Pages.Cuffs

end

end OAI.Geometry.ExoticSphere
