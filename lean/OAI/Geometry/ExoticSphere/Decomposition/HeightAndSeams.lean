import OAI.Geometry.ExoticSphere.WesternCollar
import OAI.Geometry.Manifold.CollaredManifolds

/-!
Height cuts of the constructed manifold determine oriented halves and the bar, seam and cap pieces.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Decomposition
open Manifold.Gluing Manifold.Cutting
open Function Set

open ExoticSphere
open WesternCollar

abbrev boundary : OpenManifold 3 := ⟨Boundary, atlas⟩

abbrev ambient : OpenManifold 4 := ⟨CappedManifold, capGluing.atlas⟩

abbrev HeightRange := ↥(Set.Ioo (-2 : ℝ) 2)

def shift (c v : HeightRange) : Band := ⟨(v.val-c.val)/10, by
  obtain ⟨_, _⟩ := v.prop; obtain ⟨_, _⟩ := c.prop
  exact ⟨by linarith, by linarith⟩⟩

structure Halves where
  west : Manifold.Collars.CompactBody boundary
  east : Manifold.Collars.CompactBody boundary
  opposite : east.outward = west.outward.neg
  closed : CompactSpace boundary.X
  orientation : Orientation.Field ambient

structure HeightCut (w : Halves) (c : HeightRange)
    extends ClosedCut w.west.toRegionOver w.east.toRegionOver ambient where
  west : Manifold.Orientation.PreservesOrientation w.west.orientation w.orientation (gluing.i ∘ w.west.manifold.inner.f)
  east : Manifold.Orientation.PreservesOrientation w.east.orientation w.orientation (gluing.j ∘ w.east.manifold.inner.f)
  lower : Set.range gluing.i = {x | height x ≤ c.val}
  upper : Set.range gluing.j = {x | c.val ≤ height x}
  collar_eq (v : HeightRange) (y : boundary.X) : gluing.tube (y, shift c v) = parametrize (v.val, y)

abbrev Halves.westPiece (w : Halves) : Manifold.Collars.CompactPiece 3 where
  bd := boundary
  cell := w.west
  compact_edge := w.closed

abbrev Halves.eastPiece (w : Halves) : Manifold.Collars.CompactPiece 3 where
  bd := boundary
  cell := w.east
  compact_edge := w.closed

structure HeightSplitting extends Halves where
  cutAt (c : HeightRange) : HeightCut toHalves c
  polygon : Manifold.Collars.CornerCut toHalves.eastPiece

abbrev HeightSplitting.boundaryOrientation (r : HeightSplitting) := r.west.outward

abbrev HeightSplitting.seamBody (r : HeightSplitting) := r.polygon.leftExterior

abbrev HeightSplitting.slotBody (r : HeightSplitting) := r.polygon.rightExterior

abbrev HeightSplitting.seamInclusion (r : HeightSplitting) : r.seamBody.X → boundary.X :=
  r.polygon.edgeL

abbrev HeightSplitting.slotInclusion (r : HeightSplitting) : r.slotBody.X → boundary.X :=
  r.polygon.edgeR

end Decomposition

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry

noncomputable section

open Manifold.Gluing Manifold.Cutting
open Function Set

open ExoticSphere.Incidence Manifold.TorusGluing

abbrev ExoticSphere.Decomposition.Angles := Circle × Circle

variable {n : ℕ}

structure Manifold.Collars.Partition {b : OpenManifold n} {X : Type} [TopologicalSpace X]
    (C : CollaredManifold X b) (M : Manifold.Collars.CompactPiece n) where
  point : X → M.X
  continuous : Continuous point
  edge : b.X → M.bd.X
  localDiffeo : b.atlas.LocalDiffeo M.bd.atlas edge
  collar : ∀ x t, point (C.collar.map (x, t)) = M.body.collar.map (edge x, t)
  regular : ∃ g, C.inner.domain.atlas.LocalDiffeo M.body.inner.domain.atlas g ∧
    ∀ x, M.body.inner.f (g x) = point (C.inner.f x)

structure Manifold.Collars.Split (ι : Type) (M : Manifold.Collars.CompactPiece n) where
  part : ι → Manifold.Collars.CompactPiece n
  incl (i : ι) : Manifold.Collars.Partition (part i).body M
  union : Bijective (fun z : Σ i, (part i).X => (incl z.1).point z.2)
  extendsPart (i : ι) : Manifold.Collars.OrientedOnInterior (part i) M (incl i).point

structure Manifold.Collars.CylinderDecomposition (ι : Type)
    (M : Manifold.Collars.CompactPiece 2) where
  component : ι → Manifold.Collars.Partition (Cylinder.manifold smoothTorus) M
  union : Bijective (fun z : ι × Cylinder.Space smoothTorus => (component z.1).point z.2)

/-- Ports are (seam, incident slot). -/
abbrev ExoticSphere.Decomposition.IncidentSlots (i : Seam) := {s : Slot // Incident i s}

abbrev ExoticSphere.Decomposition.Port := Σ i, ExoticSphere.Decomposition.IncidentSlots i

abbrev ExoticSphere.Decomposition.low (s : Slot) : Port := ⟨lo s, s, Or.inl rfl⟩

abbrev ExoticSphere.Decomposition.high (s : Slot) : Port := ⟨hi s, s, Or.inr rfl⟩

def ExoticSphere.Decomposition.flipSlot (s : Slot) : TorusMatrix :=
  if s = 4 ∨ s = 5 then TorusMatrix.midpointReflection else TorusMatrix.swap

abbrev ExoticSphere.Decomposition.HeightSplitting.seamPiece
    (r : ExoticSphere.Decomposition.HeightSplitting) :
    Manifold.Collars.CompactPiece 2 where
  bd := r.polygon.seam.bd
  cell := r.seamBody

abbrev ExoticSphere.Decomposition.HeightSplitting.slotPiece
    (r : ExoticSphere.Decomposition.HeightSplitting) :
    Manifold.Collars.CompactPiece 2 where
  bd := r.polygon.seam.bd
  cell := r.slotBody

/-- Signature includes regular-fiber translations. -/
structure ExoticSphere.Decomposition.SeamDecomposition
    (r : ExoticSphere.Decomposition.HeightSplitting) where
  cut : Manifold.Collars.Split Seam r.seamPiece
  slot : Manifold.Collars.CylinderDecomposition Slot r.slotPiece
  commonBoundary : Parametrization r.polygon.seam.bd ExoticSphere.Decomposition.Port
  seamBoundary (i : Seam) : Parametrization (cut.part i).bd (ExoticSphere.Decomposition.IncidentSlots i)
  boundary_eq (i : Seam) (d : ExoticSphere.Decomposition.IncidentSlots i) (t : ExoticSphere.Decomposition.Angles) :
    (cut.incl i).edge ((seamBoundary i).chart d t) = commonBoundary.chart ⟨i, d⟩ t
  lower_eq (s : Slot) (t : ExoticSphere.Decomposition.Angles) :
    (slot.component s).edge (Sum.inl t) = commonBoundary.chart (ExoticSphere.Decomposition.low s) t
  upper_eq (s : Slot) (t : ExoticSphere.Decomposition.Angles) :
    (slot.component s).edge (Sum.inr t) = commonBoundary.chart (ExoticSphere.Decomposition.high s) ((ExoticSphere.Decomposition.flipSlot s).act t)
  rotation (i : Seam) : MulAction Circle (cut.part i).X
  continuousRotation (i : Seam) :
    letI := rotation i
    ContinuousSMul Circle (cut.part i).X
  rotation_collar (i : Seam) (d : ExoticSphere.Decomposition.IncidentSlots i) (t : ExoticSphere.Decomposition.Angles) (u : Half) (a : Circle) :
    letI := rotation i
    let rim := fun p => (cut.part i).body.collar.map ((seamBoundary i).chart d p, u)
    a • rim t = rim (a * t.1, t.2)

end

end OAI.Geometry

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Decomposition
open Manifold.Gluing Manifold.Cutting
open Function Set

open Manifold.TorusGluing Incidence

abbrev Bar := Fin 4

def lowerSeam : Bar → Seam := ![0, 1, 4, 6]

def higherSeam : Bar → Seam := ![3, 2, 5, 7]

def opposedShear (k : ℤ) := TorusMatrix.invertSecond * TorusMatrix.shear k

def verticalShear (k : ℤ) := TorusMatrix.invertFirst * TorusMatrix.shear k

inductive PrismFace where | top | bottom | side deriving DecidableEq

structure MatchPath where
  bar : Bar
  zone : PrismFace
  start : Port
  stop : Port
  turn : TorusMatrix

def matchPath : Match → MatchPath := ![
  ⟨0, .top, low 0, low 1, opposedShear 2⟩,
  ⟨3, .side, high 1, high 2, verticalShear 1⟩,
  ⟨2, .bottom, high 3, low 2, opposedShear 2⟩,
  ⟨0, .side, low 3, high 0, opposedShear 1⟩,
  ⟨0, .bottom, high 4, high 5, opposedShear 1⟩,
  ⟨1, .side, low 4, low 5, verticalShear 1⟩,
  ⟨1, .top, low 6, low 7, opposedShear 1⟩,
  ⟨3, .side, high 8, high 7, verticalShear 1⟩,
  ⟨2, .top, high 6, low 8, opposedShear 1⟩,
  ⟨1, .bottom, low 9, low 10, opposedShear 0⟩,
  ⟨2, .side, high 9, high 10, verticalShear 0⟩]

abbrev HeightSplitting.matchPiece (r : HeightSplitting) := r.polygon.seam

abbrev HeightSplitting.barPiece (r : HeightSplitting) := r.polygon.L

abbrev HeightSplitting.capPiece (r : HeightSplitting) := r.polygon.R

abbrev HeightSplitting.matchToBar (r : HeightSplitting) : r.matchPiece.X → r.barPiece.bd.X :=
  r.polygon.cut.left.roundedEquiv.boundaryMap ∘ r.polygon.cut.left.gluing.i

abbrev HeightSplitting.seamToBar (r : HeightSplitting) : r.seamBody.X → r.barPiece.bd.X :=
  r.polygon.cut.left.roundedEquiv.boundaryMap ∘ r.polygon.cut.left.gluing.j

def faceRange {W : Manifold.Collars.CompactPiece 3} (t : Manifold.Collars.Prism W) :
    PrismFace → Set W.bd.X
  | .top => range t.top
  | .bottom => range t.bottom
  | .side => range t.side

structure BarDecomposition {r : HeightSplitting} (p : SeamDecomposition r) where
  bars : Manifold.Collars.Split Bar r.barPiece
  prisms (i : Bar) : Manifold.Collars.Prism (bars.part i)
  pipes : Manifold.Collars.CylinderDecomposition Match r.matchPiece
  foot m t :
    (pipes.component m).edge (Sum.inl t) = p.commonBoundary.chart (matchPath m).start t
  head m t :
    (pipes.component m).edge (Sum.inr t) =
    p.commonBoundary.chart (matchPath m).stop ((matchPath m).turn.act t)
  layout m :
    range (r.matchToBar ∘ (pipes.component m).point) ⊆
    (bars.incl (matchPath m).bar).edge '' faceRange (prisms _) (matchPath m).zone
  low b :
    range (r.seamToBar ∘ (p.cut.incl (lowerSeam b)).point) ⊆
    (bars.incl b).edge '' faceRange (prisms _) .top
  high b :
    range (r.seamToBar ∘ (p.cut.incl (higherSeam b)).point) ⊆
    (bars.incl b).edge '' faceRange (prisms _) .bottom

end Decomposition

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Decomposition
open Manifold.Gluing Manifold.Cutting
open Function Set

abbrev HeightSplitting.Y (r : HeightSplitting) : Manifold.Collars.OrientedManifold 3 :=
  r.westPiece.toCollaredPiece.orientedBoundary

variable {r : HeightSplitting}

/-- Actual removed compact seam 3. Left collar the pipe-side collar. -/
structure WestComplement (p : SeamDecomposition r) where
  west : Manifold.Collars.OrientedBody (p.cut.part 3).bd
  compact : CompactSpace west.X
  split : Manifold.Collars.OrientedCut r.Y west (p.cut.part 3).toCollaredPiece.cell.neg
  removed_eq : split.j = r.seamInclusion ∘ (p.cut.incl 3).point

variable {p : SeamDecomposition r}

abbrev WestComplement.kept (o : WestComplement p) : Manifold.Collars.CollaredPiece 2 := ⟨_, o.west⟩

abbrev WestComplement.interior (o : WestComplement p) := o.kept.inside

abbrev WestComplement.inclusion (o : WestComplement p) :
    Manifold.Collars.OrientedEmbedding o.interior r.Y := o.split.left

end Decomposition

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Decomposition
open Manifold.Gluing Manifold.Cutting
open Function Set

variable {r : HeightSplitting} {p : SeamDecomposition r}
open Incidence

def SeamDecomposition.reach (p : SeamDecomposition r) (i : Seam) : Set r.Y.X :=
  range (r.seamInclusion ∘ (p.cut.incl i).point) ∪
  ⋃ s : Slot, (r.slotInclusion ∘ (p.slot.component s).point) ''
    {z : Angles × ClosedBand |
      (lo s = i ∧ z.2.val ≤ 0) ∨ (hi s = i ∧ 0 ≤ z.2.val)}

structure WestPages (o : WestComplement p) where
  cut : Manifold.Collars.CornerCut r.westPiece
  leftPrism : Manifold.Collars.Prism cut.L
  rightPrism : Manifold.Collars.Prism cut.R
  seamPrism : Manifold.Collars.Prism cut.seam
  faceB : leftPrism.page.X → cut.leftExteriorPiece.X
  faceC : rightPrism.page.X → cut.rightExteriorPiece.X
  readB : cut.leftExteriorMap ∘ faceB = leftPrism.bottom
  readC : cut.rightExteriorMap ∘ faceC = rightPrism.top
  reachB : range (cut.edgeL ∘ faceB) = p.reach 4 ∪ p.reach 6
  reachC : range (cut.edgeR ∘ faceC) = p.reach 5 ∪ p.reach 7
  leftToWest : Manifold.Collars.OrientedEmbedding leftPrism.page.toCollaredPiece.inside o.interior.neg
  rightToWest : Manifold.Collars.OrientedEmbedding rightPrism.page.toCollaredPiece.inside.neg o.interior.neg
  viaB : o.inclusion.f ∘ leftToWest.f = cut.edgeL ∘ faceB ∘ leftPrism.page.body.inner.f
  viaC : o.inclusion.f ∘ rightToWest.f = cut.edgeR ∘ faceC ∘ rightPrism.page.body.inner.f

end Decomposition

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry

noncomputable section

open Manifold.Gluing Manifold.Cutting
open Function Set

variable {r : ExoticSphere.Decomposition.HeightSplitting}
  {p : ExoticSphere.Decomposition.SeamDecomposition r}
  {o : ExoticSphere.Decomposition.WestComplement p}

abbrev Manifold.Collars.Prism.pageCell {n : ℕ} {W : Manifold.Collars.CompactPiece (n+1)}
    (t : Manifold.Collars.Prism W) :=
  t.page.toCollaredPiece.cell

abbrev Manifold.Collars.Prism.Equator {n : ℕ} {W : Manifold.Collars.CompactPiece (n+1)}
    (t : Manifold.Collars.Prism W) :=
  Manifold.Collars.OrientedCut W.toCollaredPiece.orientedBoundary t.pageCell.neg t.pageCell

abbrev Manifold.Collars.OrientedBody.toPiece {n : ℕ} {b : OpenManifold n}
    (c : Manifold.Collars.OrientedBody b) :
    Manifold.Collars.CollaredPiece n := ⟨_, c⟩

structure ExoticSphere.Decomposition.CompressedPages
    (a : ExoticSphere.Decomposition.WestPages o) where
  D : Manifold.Collars.CollaredPiece 2
  P : Manifold.Collars.OrientedBody D.bd
  Q : Manifold.Collars.OrientedBody D.bd
  i : Manifold.Collars.CollarEmbedding D P.toPiece
  j : Manifold.Collars.CollarEmbedding D Q.toPiece
  i_boundary : i.boundaryEmbedding.f = id
  j_boundary : j.boundaryEmbedding.f = id
  seamEmbedding : Manifold.Collars.CollarEmbedding D a.cut.seam.toCollaredPiece
  leftEmbedding : Manifold.Collars.CollarEmbedding P.toPiece a.leftPrism.page.toCollaredPiece
  rightEmbedding : Manifold.Collars.CollarEmbedding Q.toPiece a.rightPrism.page.toCollaredPiece
  n_compresses : seamEmbedding.inside.Compresses
  p_compresses : leftEmbedding.inside.Compresses
  q_compresses : rightEmbedding.inside.Compresses
  leftExterior : Manifold.Collars.CollarEmbedding P.neg.toPiece a.cut.leftExteriorPiece.toCollaredPiece
  rightExterior : Manifold.Collars.CollarEmbedding Q.toPiece a.cut.rightExteriorPiece.toCollaredPiece
  b_boundary : leftExterior.boundaryEmbedding.f = seamEmbedding.boundaryEmbedding.f
  c_boundary : rightExterior.boundaryEmbedding.f = seamEmbedding.boundaryEmbedding.f
  leftEquator : a.leftPrism.Equator
  rightEquator : a.rightPrism.Equator
  leftSeam_eq : a.cut.leftSeamMap ∘ seamEmbedding.f = leftEquator.j ∘ leftEmbedding.f ∘ i.f
  rightSeam_eq : a.cut.rightSeamMap ∘ seamEmbedding.f = rightEquator.i ∘ rightEmbedding.f ∘ j.f
  leftExterior_eq : a.cut.leftExteriorMap ∘ leftExterior.f = leftEquator.i ∘ leftEmbedding.f
  rightExterior_eq : a.cut.rightExteriorMap ∘ rightExterior.f = rightEquator.j ∘ rightEmbedding.f
  compressedBoundary : Manifold.Collars.OrientedManifold 3
  cut : Manifold.Collars.OrientedCut compressedBoundary P.neg Q
  inclusion : Manifold.Collars.OrientedEmbedding compressedBoundary o.interior
  compresses : inclusion.Compresses
  inclusion_left : a.cut.edgeL ∘ leftExterior.f = o.inclusion.f ∘ inclusion.f ∘ cut.i
  inclusion_right : a.cut.edgeR ∘ rightExterior.f = o.inclusion.f ∘ inclusion.f ∘ cut.j

end

end OAI.Geometry

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Decomposition
open Manifold.Gluing Manifold.Cutting
open Function Set

open Manifold.TorusGluing Incidence

abbrev HeightSplitting.matchToCap (r : HeightSplitting) : r.matchPiece.X → r.capPiece.bd.X :=
  r.polygon.cut.right.roundedEquiv.boundaryMap ∘ r.polygon.cut.right.gluing.i

abbrev HeightSplitting.slotToCap (r : HeightSplitting) : r.slotBody.X → r.capPiece.bd.X :=
  r.polygon.cut.right.roundedEquiv.boundaryMap ∘ r.polygon.cut.right.gluing.j

namespace CapCoordinates

def u : TorusMatrix := ⟨-1, -1, 1, 2, rfl⟩

def w : TorusMatrix := ⟨1, 1, -1, 0, rfl⟩

def f : TorusMatrix := ⟨-1, 0, 1, 1, rfl⟩

def g : TorusMatrix := ⟨0, -1, 1, 2, rfl⟩

def slotTurn : Slot → TorusMatrix :=
  ![1, opposedShear 2, TorusMatrix.swap * u, w, 1, verticalShear 1, 1, opposedShear 1,
      TorusMatrix.swap * f, 1, opposedShear 0]

def slotForward : Slot → Bool :=
  ![false, true, false, false, true, false, false, true, false, false, true]

def matchTurn : Match → TorusMatrix :=
  ![1, g, f, w, TorusMatrix.midpointReflection, 1, 1, f, TorusMatrix.swap, 1, TorusMatrix.swap]

def matchForward : Match → Bool :=
  ![true, true, false, true, true, false, true, false, false, true, false]

def size : Incidence.Cap → ℝ := ![4, 2, 3, 2]

def read (i : Slot) (base : ℝ) (forward : Bool) (h : ClosedBand) : Circle :=
  let j := slotCap i
  let H := if forward then h.val else -h.val
  Circle.exp (Real.pi / size j *
    (2*((i.val : ℝ) - (firstSlot j).val) + base + (1+H)/2))

end CapCoordinates

structure CapDecomposition {r : HeightSplitting} {p : SeamDecomposition r}
    (b : BarDecomposition p) where
  caps : Manifold.Collars.Split Incidence.Cap r.capPiece
  prisms (j : Incidence.Cap) : Manifold.Collars.Prism (caps.part j)
  position (j : Incidence.Cap) : BoundaryFraming.AlternatingStrips.threeTorus.atlas.Diffeo (caps.part j).bd.atlas
  slotCoordinates (s : Slot) (z : Angles) (h : ClosedBand) :
    r.slotToCap ((p.slot.component s).point ((CapCoordinates.slotTurn s).act z, h)) =
    (caps.incl (slotCap s)).edge
      (position (slotCap s) (z, CapCoordinates.read s 0 (CapCoordinates.slotForward s) h))
  matchCoordinates (m : Match) (z : Angles) (h : ClosedBand) :
    r.matchToCap ((b.pipes.component m).point ((CapCoordinates.matchTurn m).act z, h)) =
    (caps.incl (matchCap m)).edge
      (position (matchCap m) (z, CapCoordinates.read m 1 (CapCoordinates.matchForward m) h))
  onTop (m : Match) :
    range (r.matchToCap ∘ (b.pipes.component m).point) ⊆
    range ((caps.incl (matchCap m)).edge ∘ (prisms (matchCap m)).top)

end Decomposition

end

end OAI.Geometry.ExoticSphere
