import OAI.Geometry.ExoticSphere.WesternInset

/-!
The portion of the exterior on the eastern side of the separating hypersurface consists of the
remaining western collar layer together with the bars.
-/

/-! Presents literal Z as topological pushout of [ layer ∪ bars ] along K to caps. -/

namespace OAI.Geometry.ExoticSphere.EasternCut

open Set Filter Function Metric _root_.Manifold TopologicalSpace _root_.Topology Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
open BoundaryFraming BoundaryFraming.BoundaryCycles
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CollarWidth Lattice.HorizontalFace Lattice.CircleProduct
  Lattice.FaceDecomposition Lattice.SolidTorus Lattice.Surgery Lattice.AttachingRegions
  Lattice.AttachingRegions.Unfilled
open Bars Bars.Attachment Manifold.Gluing.PairedCylinder
open Sum (inl inr)
open scoped ContDiff
noncomputable section
set_option synthInstance.maxSize 8192

open Bars.Exterior (Boundary Space attachment)
open WesternInset

variable (r : OpenUnit)

def layer := { o : West.Space | o ∈ collaredPiece.collar.truncation (toHalf r) }

def easternExterior : Set Bars.Exterior.Space := attachment.i '' layer r ∪ range attachment.j

abbrev Layer := ↥(layer r)

abbrev EasternExterior := ↥(easternExterior r)

end

end OAI.Geometry.ExoticSphere.EasternCut
