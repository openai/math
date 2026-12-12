import Mathlib.Topology.Compactification.OnePoint.Sphere
import OAI.Geometry.ExoticSphere.SphereHomology
import OAI.Geometry.ExoticSphere.TubeCoordinates
import OAI.Topology.HomologySphere.HomotopyEquivalence

/-!
The capped manifold is homeomorphic to the four-sphere exactly when a chart in the punctured
manifold covers the unit sphere of the first cap chart.
-/

namespace OAI.Geometry.ExoticSphere

open Set Filter Function _root_.Topology Metric TopologicalSpace

open TubeCoordinates TubeCoordinates.SlitTorus OAI.Topology.PuncturedSphere
noncomputable section

/-- Center the puncture inside cap 0 so an obstacle encloses all sheets on other caps. -/
def firstCapChart : EuclideanFourSpace → CappedManifold := capGluing.tubeMap 0 ∘ slitChart

theorem isOpenEmbedding_firstCapChart : IsOpenEmbedding firstCapChart :=
  (capGluing.isOpenEmbedding_tubeMap 0).comp isOpenEmbedding_slitChart

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere.CappedManifold

open Set _root_.Topology Metric
open ExoticSphere
open OAI.Topology.PuncturedSphere

set_option synthInstance.maxSize 8192

theorem homeomorphic_sphere_iff_chart_covers_firstCapSphere :
    Nonempty (CappedManifold ≃ₜ Sphere₄) ↔
      ∃ f : EuclideanSpace ℝ (Fin 4) → puncture (firstCapChart 0),
        IsOpenEmbedding f ∧
          firstCapChart '' sphere 0 1 ⊆ range (Subtype.val ∘ f) :=
  Topology.OpenCell.sphere_iff_image_sphere_subset_chart isOpenEmbedding_firstCapChart 1 zero_lt_one

end OAI.Geometry.ExoticSphere.CappedManifold
