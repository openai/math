import OAI.Geometry.ExoticSphere.CapGluing
import OAI.Geometry.Skein.SeparatingCut.RelativeFilling

/-!
Removing an open collar strip from the western piece defines a closed core in the capped manifold.
Euclidean charts describe the ambient manifold and the separating hypersurface.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace WesternInset
open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Gluing.PairedCylinder
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.AttachingRegions Bars Bars.Attachment BoundaryFraming
open scoped ContDiff
set_option synthInstance.maxSize 8192

def inclusion : West.Space → CappedManifold := capGluing.i ∘ Exterior.attachment.i

abbrev collaredPiece := West.attachment.body

theorem isClosedEmbedding_inclusion : IsClosedEmbedding inclusion :=
  capGluing.pushout.closed_left.comp Exterior.attachment.pushout.closed_left

variable (r : OpenUnit)

def collarStrip : Set West.Space := collaredPiece.collar.map '' (univ ×ˢ Iio (toHalf r))

def core : Set CappedManifold := inclusion '' (collarStrip r)ᶜ

theorem isOpen_collarStrip : IsOpen (collarStrip r) := collaredPiece.collar.emb.isOpenMap _
  (isOpen_univ.prod isOpen_Iio)

theorem mem_collarStrip_iff (y t) :
    collaredPiece.collar.map (y, t) ∈ collarStrip r ↔ t < toHalf r := by
  rw [collarStrip, collaredPiece.collar.emb.injective.mem_set_image]; exact and_iff_right (mem_univ _)

theorem isClosed_core : IsClosed (core r) :=
  isClosedEmbedding_inclusion.isClosedMap _ (isOpen_collarStrip r).isClosed_compl

end WesternInset

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
open scoped _root_.Topology _root_.Manifold ContDiff
namespace WesternInset
open Filter Function Set _root_.Manifold Metric _root_.Topology TopologicalSpace Manifold.Gluing
  Manifold.Surface Bars
open _root_.OAI.Geometry.ExoticSphere.Lattice Skein Skein.SeparatingCut Manifold.PartialDiffeomorph
set_option synthInstance.maxSize 8192

namespace SeparatingCollar

abbrev cappedStructure : SmoothStructure CappedManifold 4 where
  E := Manifold.TorusModel.E₄; H := Manifold.TorusModel.CornerSpace₄; I := Manifold.TorusModel.I₄; dim := Manifold.TorusModel.finrank_E₄

lemma finrank_four : Module.finrank ℝ AmbientSpace = 4 := finrank_euclideanSpace_fin

lemma finrank_three : Module.finrank ℝ (Skein.Euclidean 3) = 3 := finrank_euclideanSpace_fin
scoped instance euclideanCharts : ChartedSpace AmbientSpace CappedManifold := SmoothStructure.remodeled (𝓡 4) finrank_four cappedStructure
scoped instance euclideanManifold : IsManifold (𝓡 4) ∞ CappedManifold := SmoothStructure.remodeled_manifold (𝓡 4) finrank_four cappedStructure
abbrev hypersurfaceStructure := West.attachment.boundaryAtlas
scoped instance hypersurfaceCharts : ChartedSpace (Skein.Euclidean 3) West.Boundary := SmoothStructure.remodeled (𝓡 3) finrank_three hypersurfaceStructure
scoped instance hypersurfaceManifold : IsManifold (𝓡 3) ∞ West.Boundary := SmoothStructure.remodeled_manifold (𝓡 3) finrank_three hypersurfaceStructure
local instance : ChartedSpace (ℝ× Skein.Euclidean 3) (ℝ× West.Boundary) := prodChartedSpace ℝ ℝ _ _

private instance : Nonempty West.Boundary :=
  ⟨West.attachment.q (Sum.inl (SolidTorus.solid.collar.boundary (1 : Manifold.TorusModel.Torus)))⟩

private instance : Nonempty (West.Boundary × (OpenUnit : Type)) :=
  ⟨Classical.choice inferInstance, ⟨1/2, by constructor <;> norm_num⟩⟩

end SeparatingCollar
end WesternInset

end

end OAI.Geometry.ExoticSphere
