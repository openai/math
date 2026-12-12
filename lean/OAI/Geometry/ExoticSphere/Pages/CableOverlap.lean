import OAI.Geometry.ExoticSphere.Annulus.Overlap
import OAI.Geometry.ExoticSphere.Decomposition.CableCover
import OAI.Geometry.ExoticSphere.Decomposition.FillingCharts
import OAI.Geometry.ExoticSphere.Pages.BindingBound
import OAI.Geometry.ExoticSphere.Pages.Overlap

/-!
The two ordered collars determine the cable overlap on the three-holed page and its base change
comparison.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Pages.Overlap
open Decomposition Charge.Collar

def legs : Fin 2 ≃ IncidentSlots 7 :=
  Equiv.ofBijective cableSlots (by
    constructor
    · change ∀ ⦃i j⦄, cableSlots i = cableSlots j → i = j
      decide
    · change ∀ d, ∃ i, cableSlots i = d
      decide)

def cableVertex : Seams.CablePresentation Seams.decomposition legs :=
  Seams.cablePresentation (Seams.vertexModel 7) (by decide) legs

end Pages.Overlap

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages

def cableOverlap :
    CableEvaluation.CableEmbedding (cuffBinding .three) Annulus.parallelCores.models
      Decomposition.Seams.decomposition :=
  Overlap.overlap (P := Decomposition.Seams.decomposition) (L := Checkerboard.threeCuffPage)
    (b := cuffBinding .three)
    (Excision.Phase.algebraAction .lifted) Cuffs.pairingIdentification
      Overlap.cableVertex.boundaryCharts

end Pages

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages

open Skein.EnhancedSewing Pages Decomposition CableEvaluation AnnularWords in
private structure CableComparison {h : CategoryTheory.BigradedDG.Morita.PerfectHulls}
    {R : PhasedCategories} {a : Page h R} {b : a.CornerData}
    {r : HeightSplitting} {P : SeamDecomposition r} {m : Models} (p : CableEmbedding b m P) where
  diagonal : p.DiagonalComparison

private def cableComparison :
    CableComparison (Overlap.overlap (P := Decomposition.Seams.decomposition) (L := Checkerboard.threeCuffPage)
        (b := cuffBinding .three)
      (Excision.Phase.algebraAction .lifted) Cuffs.pairingIdentification Overlap.cableVertex.boundaryCharts) :=
  ⟨Overlap.fillingBaseChange (P := Decomposition.Seams.decomposition) (L := Checkerboard.threeCuffPage)
      (b := cuffBinding .three)
    (Excision.Phase.algebraAction .lifted) Cuffs.pairingIdentification
      Overlap.cableVertex.boundaryCharts
    (Excision.Phase.placementAction .lifted) (Annulus.ParallelCores.iterated_overlap_base_change .lifted)⟩

def cableBaseChange : cableOverlap.DiagonalComparison :=
  CableComparison.diagonal (p := cableOverlap) cableComparison

end Pages

end

end OAI.Geometry.ExoticSphere
