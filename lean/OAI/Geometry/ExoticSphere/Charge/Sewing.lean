import OAI.CategoryTheory.DG.DerivedBimodule.PointedRetract
import OAI.Geometry.ExoticSphere.Annulus.TorusCharts
import OAI.Geometry.ExoticSphere.Charge.Localization
import OAI.Geometry.ExoticSphere.Charge.LocalizedSewing
import OAI.Geometry.ExoticSphere.Charge.PhaseGeneration
import OAI.Geometry.ExoticSphere.Decomposition.SewingBaseChange
import OAI.Geometry.ExoticSphere.SlotAction.SegalReplacement
import OAI.Geometry.ExoticSphere.Sweep.Sliding
import OAI.Geometry.ExoticSphere.Sweep.WidthTwo
import OAI.Geometry.Skein.SpatialAlgebra.DisjointActions

/-!
Charge decomposition respects sewing both for the full gluing and when one factor is omitted.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge.Sewing

open CollarSlots SlotAction Decomposition Sweep Skein.EnhancedSewing
open Decomposition.Seams.Sewing

def sites : (b : Bool) → Incidence.Slot → TorusCollar AnnularWords.models
    (nil .lifted (ambientPiece Seams.westComplement b))
  | true => (Annulus.TorusCharts.charts AnnularWords.models).site
  | false => restrictedDecomposition.slots false

private lemma site_eq {n : ℕ} {M N : Manifold.Collars.OrientedManifold n}
    {x y : Manifold.Collars.OrientedEmbedding M N} (h : x.f = y.f) :
    x = y := by
  cases x; cases y; cases h; rfl

def atlas : SlotGeometry Seams.westComplement where
  toSlotAtlas := restrictedDecomposition
  site := sites
  precise := by
    rintro (_|_)
    · rfl
    funext s
    apply site_eq
    funext ⟨z, w⟩
    exact ((Annulus.TorusCharts.charts AnnularWords.models).placement_eq s z w).trans
      (restrictedDecomposition.slot_full s z w).symm

end Charge.Sewing

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge
namespace Sewing

open SlotAction OAI.CategoryTheory.DG

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions

abbrev collarDiagram :=
  Excision.Chamber.enhancedModel.realization
    Decomposition.Seams.Sewing.restrictedDecomposition .lifted

def slotActions :
    SweepCompatibility Excision.bandAdjunctions.cylinderOps Annulus.annularHolonomy.pin where
  sweepSystem := Sweep.cyclicSweep AnnularWords.models
  vac := Sweep.sweep_graph_descent.vac
  disjointCommute := Excision.Chamber.reflection.espalier
  slidingLaw := Sweep.sweep_slides AnnularWords.models

abbrev fullAndOmitted := atlas.localizedAmbient slotActions localizedCollars

lemma generates_tangles :
    PhasedTangles.GeneratedByRetracts Excision.phaseLift.phased Excision.bandAdjunctions.cylinderOps
      atlas.toSlotAtlas :=
  PhaseGeneration.generates_actuals atlas.toSlotAtlas (Excision.Chamber.reflection.hullComparison
      CategoryTheory.BigradedDG.perfectHulls) (Excision.Chamber.reflection.hullData
      CategoryTheory.BigradedDG.perfectHulls)
    (Annulus.parallelCores.model .lifted)

lemma grid_base_change (b) :
    GluingSquare.BeckChevalley (Excision.Chamber.enhancedModel.restrictedDiagram
        atlas.toSlotAtlas .lifted) b :=
  Decomposition.Seams.Sewing.restricted_baseChange Excision.Chamber.enhancedModel
    (Excision.Chamber.enhancedModel.classComparison .lifted)
    (Skein.SpatialAlgebra.CoverGeneratedLocal.labelledDiagram
        (Excision.Chamber.chamberExtension.covered .lifted)
        (Excision.Chamber.chamberPair.isLocal .lifted))
    (Decomposition.Seams.Sewing.universalBaseChange (Excision.Seam.rigidSegal .lifted)) b

attribute [local instance] sifted_tensor hasSegalReplacements

def constructSewing : LocalizedSewing Localization.sewingAction collarDiagram fullAndOmitted :=
  ofGridBaseChange Excision.Chamber.enhancedModel atlas slotActions generates_tangles
    Localization.collarLocalization (sp := Localization.collarSystem.vacuum)
    Localization.collarSystem.denominators Localization.collarSystem.localizedAction
      CategoryTheory.BigradedDG.moduleLocalization grid_base_change

opaque sealedSewing : {t : LocalizedSewing Localization.sewingAction collarDiagram fullAndOmitted // t = constructSewing} := ⟨_, rfl⟩

def localizedSewing : LocalizedSewing Localization.sewingAction collarDiagram fullAndOmitted :=
  sealedSewing.val

end Sewing

def chargeSewing :
    Collar.OmissionDiagram localizedCollars Decomposition.Seams.westComplement
      (Annulus.TorusCharts.charts Annulus.parallelCores.models).window :=
  Sewing.localizedSewing.omissionDiagram

namespace Sewing

abbrev baseChange : SlotAction.InterpretedAction Localization.sewingAction chargeSewing :=
  localizedSewing.baseChange

end Sewing
end Charge

end

end OAI.Geometry.ExoticSphere
