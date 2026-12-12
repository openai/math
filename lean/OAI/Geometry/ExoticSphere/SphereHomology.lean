import OAI.AlgebraicTopology.SingularHomology.LocalHomology
import OAI.Geometry.ExoticSphere.EulerCharacteristic
import OAI.Geometry.ExoticSphere.SimpleConnectivity
import OAI.Geometry.Manifold.TangentOrientation

/-!
Simple connectivity and Euler characteristic two imply that the capped manifold has the integral
homology of the four-sphere. Simple connectivity also gives an orientation of its tangent spaces.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

open _root_.Manifold OAI.AlgebraicTopology.SingularHomology
  OAI.AlgebraicTopology.SingularHomology.HomologyFourSphere CapGluing _root_.OAI.Geometry.ExoticSphere.Lattice Bars.Exterior
open scoped ContDiff
universe u
set_option synthInstance.maxSize 8192

theorem locallyEuclidean_cappedManifold : LocalHomology.HasEuclideanCharts CappedManifold 4 :=
  LocalHomology.euclideanCharts Manifold.TorusModel.I₄ Manifold.TorusModel.finrank_E₄

theorem eulerCharacteristic_cappedManifold (k : Type u) [Field k] :
    HasEulerChar k CappedManifold 2 :=
  EulerCharacteristic.capped attachment capGluing

theorem sphereHomology_cappedManifold : HomologyFourSphere.HasSphereHomology CappedManifold :=
  hasSphereHomology locallyEuclidean_cappedManifold (eulerCharacteristic_cappedManifold ℚ)

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

open Function Set Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Module
  Manifold.TangentOrientation Manifold.TangentOrientation.AtlasOrientation CapGluing ExoticSphere
open scoped ContDiff

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Manifold.TorusModel.CornerSpace₄ X]
  [IsManifold Manifold.TorusModel.I₄ ∞ X]

/-- Simply-connected candidate can be oriented in the genuine tangent definition. -/
lemma orientable_cappedManifold :
    Nonempty (AtlasOrientation Manifold.TorusModel.I₄ CappedManifold 4) := by
 let _ : LocallyPathConnectedSpace OAI.Geometry.Manifold.TorusModel.CornerSpace₄ := by
   change LocallyPathConnectedSpace (Manifold.TorusModel.E₄); infer_instance
 let _ : LocallyPathConnectedSpace CappedManifold :=
   ChartedSpace.locallyPathConnectedSpace Manifold.TorusModel.CornerSpace₄ CappedManifold
 exact OrientationCover.nonempty_atlasOrientation Manifold.TorusModel.finrank_E₄

end

end OAI.Geometry.ExoticSphere
