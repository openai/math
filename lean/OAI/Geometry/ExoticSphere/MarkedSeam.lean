import OAI.Geometry.ExoticSphere.CapGluing

/-!
The seam joining components 2 and 5 has a signed product collar. Its negative half lies in the
exterior and its positive half lies in the fourth cap.
-/

/-! ## Slot 2|5 in `CappedManifold` -/

namespace OAI.Geometry.ExoticSphere.MarkedSeam

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.TorusGluing Manifold.Gluing.PairedCylinder
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.AttachingRegions Lattice.CableFilling Lattice.CollarWidth Bars Bars.Pairing
  Bars.Attachment BoundaryFraming BoundaryFraming.AlternatingStrips
open BoundaryFraming.ArcCoordinates BoundaryFraming.BoundaryCycles
open scoped ContDiff
noncomputable section
open Sum (inl inr)
set_option synthInstance.maxSize 8192

abbrev capArcIndex : ArcIndex 1 := 1

abbrev exteriorRow : CycleIndex := inr (inr (inr capArcIndex))

def collar (z : Manifold.TorusModel.Torus) (t : ClosedBand) (u : Band) : CappedManifold :=
  capGluing.tube (componentInclusion 3 (z, pieceArc capArcIndex t), u)

theorem collar_neg (z : Manifold.TorusModel.Torus) (t : ClosedBand) (u : Half) :
    collar z t (Band.neg u) = capGluing.i
    (Exterior.attachment.i
      ((WestCorner.corner West.attachment).blue.map (pieceCoord exteriorRow z t,u))) := by
  rw (transparency := .default) [collar, capGluing.tube_neg, CapGluing.framedExterior_collar,
      (framing_fourth Exterior.attachment).on_piece]
  exact congrArg capGluing.i (Exterior.attachment.collar_west _ _)

def openCollar (x : (Manifold.TorusModel.Torus × Band) × Band) : CappedManifold :=
  collar x.1.1 (ClosedBand.into x.1.2) x.2

/-- Exact torus automorphism and orientation of time on the O slot. -/
theorem exteriorRow_coordinates (x : Manifold.TorusModel.Torus) (t : ClosedBand) :
    pieceCoord exteriorRow x t = (((8 : Slot), TorusMatrix.invertSecond.act x), t) := by
  rfl

end

end OAI.Geometry.ExoticSphere.MarkedSeam
