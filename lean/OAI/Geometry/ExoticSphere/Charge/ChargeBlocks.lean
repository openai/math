import OAI.Geometry.ExoticSphere.Annulus.CoreDegreeBounds
import OAI.Geometry.ExoticSphere.Annulus.Overlap
import OAI.Geometry.ExoticSphere.Charge.Sewing
import OAI.Geometry.ExoticSphere.Charge.TorusLines
import OAI.Geometry.ExoticSphere.Charge.VerticalFibers
import OAI.Geometry.ExoticSphere.PageResolution.OverlapBound
import OAI.Geometry.ExoticSphere.PageResolution.PantsGeneration
import OAI.Geometry.ExoticSphere.SlotActions.VertexSpectra
import OAI.Geometry.ExoticSphere.VertexGenerators
import OAI.Geometry.Skein.SolidTorus.WeightGeneration

/-!
The vertex offsets determine the vacuum blocks and the algebra comparison between the full gluing
and the omission.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge.Offset
open PageResolution Skein.EnhancedSewing

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions

private theorem apart : PantsGeneration.OrthogonalToUnlifted Excision.phaseLift.phased :=
  fun x h => Excision.Chamber.reflection.forgetfulTransport_orthogonal
    Excision.Phase.liftDecomposition (phasedPage 2)
    (emptyTangle (h := .bare) (M := Pages.PlanarCurves.slab 2)) x
    (fun e => h (e.mp ⟨emptyTangle (h := .lifted) (M := Pages.PlanarCurves.slab 2), rfl⟩))

/-- Shared generating deck on bare pants. -/
def pantsGenerators :
    GeneratingFamily Excision.phaseLift.phased Excision.bandAdjunctions.cylinderOps :=
  PantsGeneration.generatingFamily Annulus.ParallelCores.diagrams
    (Annulus.BandDuality.dualityLaws (F := Annulus.MixedDiagrams.diagramActions) Excision.phaseLift
        Annulus.ParallelCores.diagrams.operations Excision.bandAdjunctions)
      Excision.Chamber.reflection.forgetfulTransport
    (Excision.Chamber.reflection.forgetfulTransport_ff Excision.Phase.liftDecomposition
        (phasedPage 2) (Pages.PlanarCurves.vanish_zero 2)
      (Pages.PlanarCurves.vanish_one 2))
    apart Annulus.ParallelCores.vacuum_degree_bound (Annulus.ParallelCores.pageFamily
        Manifold.PlanarMulticurve.twoOrThree_two)

theorem pants_nonpositive : VertexAction.PantsNonpositive pantsGenerators := by
  rintro Y l x z a b d ⟨u, g, n⟩
  exact SlabSeparation.crisp pantsGenerators (Excision.Phase.placementAction .bare)
    (Annulus.ParallelCores.iterated_overlap_base_change .bare)
    Y l a b u g n

end Charge.Offset

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

namespace Charge

namespace Offset

theorem shortLegs :
    VertexAction.ShortLegs Decomposition.Seams.Sewing.restrictedDecomposition.slotActions :=
  fun d _ => Decomposition.Seams.Sewing.restrictedDecomposition.armInclusion_else d

theorem axisBound :
    Skein.SolidTorus.ParallelAndCableGeneration Annulus.MixedDiagrams.mixedEvaluation :=
  Skein.SolidTorus.ParallelReduction.parallelAndCableGeneration
    Annulus.MixedDiagrams.mixedEvaluation Annulus.MixedDiagrams.diagramSystem
    (Annulus.parallelCores.model .bare) (Annulus.parallelCores.model .lifted)
    Annulus.MixedDiagrams.tube_transfer

theorem blockData :
    VertexAction.BlockData Annulus.MixedDiagrams.mixedEvaluation Decomposition.Seams.vertexModel
      Localization.collarSystem.actions :=
  VertexAction.blockData Annulus.MixedDiagrams.mixedEvaluation Decomposition.Seams.vertexModel
    Localization.collarSystem.actions Diagram.diagramInduction Diagram.woven_torusInduction
    axisBound (Annulus.parallelCores.model .bare) pants_nonpositive shortLegs
    (fun i => VerticalFiber.BaseRanks.generated_bare Localization.collarSystem.actions.bare
        (VerticalFiber.bare_base_ranks i)
      (shortLegs (Decomposition.Seams.vertexModel i).distinguishedBoundary))

theorem blocks_and_bound :
    (∀ i, (localizedCollars.v i).BlockLaws torusLines) ∧ GeneratorBound Localization.collarLocalization
      Annulus.MixedDiagrams.mixedEvaluation Decomposition.Seams.vertexModel torusLines :=
  of_blockData TorusLines.classification Localization.collarSystem.returns blockData
    Localization.collarSystem.translations rfl rfl

theorem generatorBound :
    GeneratorBound Localization.collarLocalization Annulus.MixedDiagrams.mixedEvaluation
      Decomposition.Seams.vertexModel torusLines :=
  blocks_and_bound.2

end Offset

theorem vertex_charge_blocks : ∀ i, (localizedCollars.v i).BlockLaws torusLines :=
  Offset.blocks_and_bound.1

end Charge

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge

theorem Vacuum.vacuum_blocks :
    SlotAction.CompatibleLocalization chargeSewing Sewing.baseChange Sewing.collarDiagram
      torusLines :=
  Sewing.localizedSewing.vacuum_block torusLines vertex_charge_blocks

theorem chargeSewing_vacuum : chargeSewing.respectsDegrees torusLines :=
  Vacuum.vacuum_blocks.works

end Charge

end

end OAI.Geometry.ExoticSphere
