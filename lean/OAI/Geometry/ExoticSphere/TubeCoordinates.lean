import OAI.Geometry.Manifold.TorusModel
import OAI.Topology.SphereRecognition

/-!
Inverse stereographic projection in both circle factors gives an open Euclidean chart on the slit
torus tube.
-/

namespace OAI.Geometry.ExoticSphere

open Function _root_.Topology Filter Set TopologicalSpace
open Metric (closedBall ball isOpen_ball)

namespace TubeCoordinates
open TubeCoordinates OAI.Topology.PuncturedSphere

abbrev EuclideanFourSpace := EuclideanSpace ℝ (Fin 4)

end TubeCoordinates

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open Set Filter Function _root_.Topology Metric

namespace TubeCoordinates.SlitTorus
open TubeCoordinates _root_.Manifold
noncomputable section

private instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

private abbrev pole : Circle := 1

private abbrev invStereo : OpenPartialHomeomorph (Manifold.TorusModel.Euclidean 1) Circle :=
  (stereographic' 1 pole).symm

private lemma isOpenEmbedding_invStereo : IsOpenEmbedding invStereo :=
  invStereo.isOpenEmbedding (stereographic'_target ..)

/-- Explicit chart in the model torus tube outside meridian and longitude walls. -/
def slitChart : EuclideanFourSpace → OAI.Geometry.Manifold.TorusModel.Tube := Prod.map (Prod.map invStereo invStereo) id ∘
  (ContinuousLinearEquiv.ofFinrankEq (F := Manifold.TorusModel.E₄) (by simp) :
      EuclideanFourSpace ≃L[ℝ] Manifold.TorusModel.E₄)

theorem isOpenEmbedding_slitChart : IsOpenEmbedding slitChart := by
  let F : EuclideanFourSpace ≃L[ℝ] OAI.Geometry.Manifold.TorusModel.E₄ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact (((isOpenEmbedding_invStereo.prodMap isOpenEmbedding_invStereo).prodMap
        Topology.IsOpenEmbedding.id).comp F.toHomeomorph.isOpenEmbedding)

end
end TubeCoordinates.SlitTorus

end OAI.Geometry.ExoticSphere
