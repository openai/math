import Mathlib.FieldTheory.Finite.Basic
import OAI.Geometry.ExoticSphere.SphereHomology
import OAI.Topology.HomologySphere.HomotopyEquivalence
import OAI.Topology.PuncturedSphere
import OAI.Topology.Subspaces.Contractibility

/-!
The constructed compact four-manifold is homotopy equivalent to the four-sphere.
-/

namespace OAI.Geometry.ExoticSphere.HomotopyType

open ExoticSphere

/-- The coordinate disks on the capped `CappedManifold` give the open Euclidean pages required
by the polygon construction's collapse theorem. -/
theorem exists_euclidean_neighborhood : Topology.LocalHomology.HasCharts CappedManifold 4 := by
  intro x
  obtain ⟨f, hf, hx⟩ := locallyEuclidean_cappedManifold x
  exact ⟨⟨f, hf⟩, hx⟩

/-- The two ordinary singular complexes use the same positive-degree cycles and boundaries. -/
theorem nonempty_homotopyEquiv_sphere :
    Nonempty (ContinuousMap.HomotopyEquiv CappedManifold Topology.PuncturedSphere.Sphere₄) := by
  let : LocallyPathConnectedSpace OAI.Geometry.Manifold.TorusModel.CornerSpace₄ :=
    inferInstanceAs (LocallyPathConnectedSpace Manifold.TorusModel.E₄)
  let : LocallyPathConnectedSpace CappedManifold :=
    ChartedSpace.locallyPathConnectedSpace Manifold.TorusModel.CornerSpace₄ _
  apply Topology.HomologySphere.EuclideanChart.nonempty_homotopyEquiv_sphere
    exists_euclidean_neighborhood
  intro i hi
  exact sphereHomology_cappedManifold.subsingleton_of_ne (i + 1) (Nat.succ_ne_zero i) hi

end OAI.Geometry.ExoticSphere.HomotopyType
