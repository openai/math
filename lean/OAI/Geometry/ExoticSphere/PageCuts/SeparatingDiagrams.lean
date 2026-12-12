import OAI.Geometry.Manifold.Collars.SquareCoordinates
import OAI.Geometry.Skein.OrientedPages

/-!
Two separating cuts determine endpoint rows on the two sides of a diagram.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PageCuts
open Manifold.Collars.InteriorCuts Skein.TangleCategory
open Set Function Manifold.Gluing Manifold.Cutting Skein
open Manifold.SupportedIsotopy (axes)
open scoped _root_.Topology

structure PortSurface where
  Y : Manifold.Collars.OrientedManifold 2
  Port : Type
  [fin : Finite Port]
  slot : Port → Manifold.Collars.OrientedEmbedding Manifold.Collars.openSquare Y
  cover (x) : ∃ i, x ∈ range (slot i).f
  sep : Pairwise fun i j => Disjoint (range (slot i).f) (range (slot j).f)

attribute [instance] PortSurface.fin

def single : PortSurface where
  Y := Manifold.Collars.openSquare
  Port := Unit
  slot _ := .refl Manifold.Collars.openSquare
  cover x := ⟨(), x, rfl⟩
  sep := fun _ _ h => (h (Subsingleton.elim ..)).elim

structure PortEmbedding (F G : PortSurface) where
  inc : Manifold.Collars.OrientedEmbedding F.Y G.Y
  dst : F.Port → G.Port
  interval : F.Port → LittleDisks.LittleDisk ℝ
  via (i) :
    (F.slot i).comp inc = (Manifold.Collars.SquareCoordinates.scaleFirst (interval i)).comp (G.slot (dst i))

abbrev SinglePortEmbedding (F : PortSurface) := PortEmbedding F single

variable {F G H : PortSurface}

def PortEmbedding.seq (a : PortEmbedding F G) (b : PortEmbedding G H) : PortEmbedding F H where
  inc := a.inc.comp b.inc
  dst := b.dst ∘ a.dst
  interval i := b.interval (a.dst i) * a.interval i
  via i := by
    change ((F.slot i).comp a.inc).comp b.inc = _
    rw [a.via, Manifold.Collars.SquareCoordinates.scaleFirst_mul]
    exact congrArg (Manifold.Collars.OrientedEmbedding.comp _) (b.via _)

def SinglePortEmbedding.plateMap (a : SinglePortEmbedding F) :
    Manifold.Collars.OrientedEmbedding F.Y Manifold.Collars.planeDisk :=
  a.inc.comp Manifold.Collars.SquareCoordinates.toDisk

lemma PortEmbedding.eqn (a : PortEmbedding F G) (i : F.Port) (x : Manifold.Collars.openSquare.X) :
    a.inc.f ((F.slot i).f x) = (G.slot (a.dst i)).f ((Manifold.Collars.SquareCoordinates.scaleFirst
          (a.interval i)).f x) :=
  congrArg (fun p => p.f x) (a.via i)

lemma PortEmbedding.sep (a : PortEmbedding F G) {i j : F.Port} (h : i ≠ j)
    (e : a.dst i = a.dst j) :
    Disjoint (a.interval i).openBall (a.interval j).openBall := by
  apply disjoint_left.mpr
  intro y hy hz
  let p : Manifold.Collars.openSquare.X := (⟨y, abs_lt.mp ((a.interval i).fits_openBall hy)⟩, 0)
  obtain ⟨x, hx⟩ := (Manifold.Collars.SquareCoordinates.scaleFirst_mem _ p).mpr hy
  obtain ⟨w, hw⟩ := (Manifold.Collars.SquareCoordinates.scaleFirst_mem _ p).mpr hz
  have he : (F.slot i).f x = (F.slot j).f w := by
    apply a.inc.inj
    rw [a.eqn, a.eqn, e, hx, hw]
  exact disjoint_left.mp (F.sep h) (mem_range_self x) ⟨w, he.symm⟩

lemma SinglePortEmbedding.viaPlate (a : SinglePortEmbedding F) (i : F.Port) :
    (F.slot i).comp a.plateMap =
      (Manifold.Collars.SquareCoordinates.scaleFirst (a.interval i)).comp
        Manifold.Collars.SquareCoordinates.toDisk :=
  congrArg (fun p => p.comp Manifold.Collars.SquareCoordinates.toDisk) (a.via i)

lemma SinglePortEmbedding.separated (a : SinglePortEmbedding F) :
    Pairwise fun i j => Disjoint (a.interval i).openBall (a.interval j).openBall :=
  fun _ _ h => a.sep h (show (() : Unit) = () from rfl)

/-- x-coordinate at collar depth. Side `false` has its collar on right. -/
def seamX (d : Bool) (t : OpenUnit) : Band :=
  ⟨if d then -1+t.val else 1-t.val, by
    split <;> constructor <;> linarith [t.2.1, t.2.2]⟩

structure PreservesEnd (d : Bool) {Y Z : Manifold.Collars.OrientedManifold 2}
    {U : Manifold.Collars.OrientedManifold 3}
    (b : OpenCollar Y.toOpenManifold U) (i : Manifold.Collars.OrientedEmbedding U (slab Z))
      (j : Manifold.Collars.OrientedEmbedding Y Z) : Prop where
  eqn (y t) : i.f (b.innerCollar (y, t)) = (j.f y, seamX d t)
  detects (x t) : (i.f x).2 = seamX d t → ∃ y, x = b.innerCollar (y, t)

structure SectorMerge (d : Bool) (F : PortSurface) {U : Manifold.Collars.OrientedManifold 3}
    (b : OpenCollar F.Y.toOpenManifold U) where
  mid : PortSurface
  entry : PortEmbedding F mid
  into : Manifold.Collars.OrientedEmbedding U (slab mid.Y)
  end_ok : PreservesEnd d b into entry.inc
  sink : SinglePortEmbedding mid

lemma PreservesEnd.post {d : Bool} {Y Z : Manifold.Collars.OrientedManifold 2}
    {U : Manifold.Collars.OrientedManifold 3}
    {b : OpenCollar Y.toOpenManifold U} {i : Manifold.Collars.OrientedEmbedding U (slab Z)}
      {j : Manifold.Collars.OrientedEmbedding Y Z}
    {V : Manifold.Collars.OrientedManifold 2} (h : PreservesEnd d b i j)
      (k : Manifold.Collars.OrientedEmbedding Z V) :
    PreservesEnd d b (i.comp k.onCylinder) (j.comp k) where
  eqn y t := congrArg k.onCylinder.f (h.eqn y t)
  detects := h.detects

namespace SectorMerge
variable {d : Bool} {U : Manifold.Collars.OrientedManifold 3} {b : OpenCollar F.Y.toOpenManifold U}
  (h : SectorMerge d F b)

def mergedPort : SinglePortEmbedding F := h.entry.seq h.sink

def merge : Manifold.Collars.OrientedEmbedding U (slab Manifold.Collars.planeDisk) :=
  h.into.comp h.sink.plateMap.onCylinder

lemma compatible : PreservesEnd d b h.merge h.mergedPort.plateMap :=
  h.end_ok.post h.sink.plateMap

end SectorMerge

def AdmitsCollarMotion {M N : Manifold.Collars.OrientedManifold 3}
    (i : Manifold.Collars.OrientedEmbedding M N) (s : Set M.X) :
    Prop :=
  ∃ f : ℝ → Manifold.Collars.OrientedEmbedding N N, (f 0).f = id ∧
    (realLine.prod N.atlas).SmoothMap N.atlas (fun p => (f p.1).f p.2) ∧
    (∀ t, MapsTo (f t).f (range i.f) (range i.f)) ∧
    range (f 1).f ⊆ range i.f ∧
    (∀ t x, x ∈ s → (f t).f =ᶠ[𝓝 (i.f x)] id)

structure EndpointPairings where
  Leg : Bool → Type
  [fin (ν : Bool) : Finite (Leg ν)]
  bit (ν : Bool) : Leg ν → Bool
  tau (d ν : Bool) : Leg ν → Leg ν
  involutive (d ν : Bool) : Involutive (tau d ν)
  moves (d ν : Bool) (x : Leg ν) : tau d ν x ≠ x

attribute [instance] EndpointPairings.fin

namespace EndpointPairings

abbrev All (L : EndpointPairings) := Σ ν, L.Leg ν

variable (L : EndpointPairings)

def turn (d : Bool) : L.All → L.All
  | ⟨ν,x⟩ => ⟨ν,L.tau d ν x⟩

lemma turn_involutive (d : Bool) : Involutive (L.turn d)
  | ⟨ν,x⟩ => congrArg (Sigma.mk ν) (L.involutive d ν x)

def follow : List Bool → L.All → L.All
  | [] => id
  | d::w => follow w ∘ L.turn d

end EndpointPairings

/-- Positions and frames of the feet, z=0. -/
structure EndpointRows (L : EndpointPairings) (F : PortSurface) where
  port (ν : Bool) : L.Leg ν → F.Port
  y (ν : Bool) : L.Leg ν → Band
  endpoints (ν : Bool) : Configuration F.Y

variable {L : EndpointPairings}

namespace EndpointRows

variable (p : EndpointRows L F)

def point (ν : Bool) (x : L.Leg ν) : F.Y.X :=
  (F.slot (p.port ν x)).f (p.y ν x, 0)

def localFrame (ν : Bool) (x : L.Leg ν) : ℝ × ℝ →L[ℝ] Skein.Euclidean 2 :=
  pullFrame Manifold.Collars.openSquare.toOpenManifold (F.slot (p.port ν x)).f (p.endpoints ν).w
    (p.y ν x, 0)

def atPort : L.All → F.Port
  | ⟨ν,x⟩ => p.port ν x

structure Compatible : Prop where
  sites (ν : Bool) : ((p.endpoints ν).sites : Set F.Y.X) = (range (p.point ν) : Set F.Y.X)
  inj (ν : Bool) : Injective (p.point ν)
  bb (ν : Bool) (x : L.Leg ν) :
    0 < p.localFrame ν x (0, 1) 0 ∧ p.localFrame ν x (0, 1) 1 = 0
  bit (ν : Bool) (x : L.Leg ν) :
    if L.bit ν x then p.localFrame ν x (1, 0) 1 < 0
    else 0 < p.localFrame ν x (1, 0) 1

structure Alternate : Prop where
  even (ν : Bool) (i : F.Port) : Even {x | p.port ν x = i}.ncard
  parity (ν : Bool) (x : L.Leg ν) :
    L.bit ν x = true ↔ Even {z | p.port ν z = p.port ν x ∧ p.y ν z < p.y ν x}.ncard

end EndpointRows

/-- Pairing criterion on a support. -/
structure PairedColorings {X ι : Type} [TopologicalSpace X] (S : Set X)
    (tip : ι → X) (tau : ι → ι) : Prop where
  mem (x) : tip x ∈ S
  separates (c d : X → Bool) :
    ContinuousOn c S → ContinuousOn d S → c ∘ tip = d ∘ tip → EqOn c d S
  attainable (a : ι → Bool) :
    (∃ c, ContinuousOn c S ∧ c ∘ tip = a) ↔ ∀ x, a (tau x) = a x

def xy (p : (slab Manifold.Collars.planeDisk).X) : ℝ × ℝ :=
  (p.2.val, (axes p.1.val).1)

def zaxis : (slab Manifold.Collars.planeDisk).atlas.E := (axes.symm (0, 1), 0)

structure BlackboardFramed {U : Manifold.Collars.OrientedManifold 3}
    (j : Manifold.Collars.OrientedEmbedding U (slab Manifold.Collars.planeDisk))
    (w : Frame U.toOpenManifold) : Prop where
  clear : InjOn (xy ∘ j.f) (TangleCategory.support w)
  lapel (x) : x ∈ TangleCategory.support w → ∃ v, ∃ r : ℝ, 0 < r ∧
    FramedFamily.derivAt U.toOpenManifold (slab Manifold.Collars.planeDisk).toOpenManifold j.f x v = r • zaxis ∧
    0 < w x v 0 ∧ w x v 1 = 0

section
variable {Y : Manifold.Collars.OrientedManifold 2} {M : Manifold.Collars.OrientedManifold 3}
  {U : Bool → Manifold.Collars.OrientedManifold 3}

def sideInclusion (s : Manifold.Collars.InteriorCuts.SeparatingCut Y M (U false) (U true)) :
    (d : Bool) → Manifold.Collars.OrientedEmbedding (U d) M
  | false => s.west
  | true => s.east

def cutCollar (s : Manifold.Collars.InteriorCuts.SeparatingCut Y M (U false) (U true)) :
    (d : Bool) → OpenCollar Y.toOpenManifold (U d)
  | false => s.openCollarW
  | true => s.openCollarE

end

structure SeparatingDiagram (L : EndpointPairings) where
  cutSurface : PortSurface
  ambient : Manifold.Collars.OrientedManifold 3
  U : Bool → Manifold.Collars.OrientedManifold 3
  cut : Manifold.Collars.InteriorCuts.SeparatingCut cutSurface.Y ambient (U false) (U true)
  sectorMerge (d : Bool) : SectorMerge d cutSurface (cutCollar (U := U) cut d)
  endpoints : EndpointRows L cutSurface
  links : Bool → Link ambient

namespace SeparatingDiagram

variable (C : SeparatingDiagram L)

abbrev side (d : Bool) := sideInclusion (U := C.U) C.cut d

abbrev collar (d : Bool) := cutCollar (U := C.U) C.cut d

def strand (d ν : Bool) : Frame (C.U d).toOpenManifold :=
  pullFrame _ (C.side d).f (C.links ν).w

def collarMark (d ν : Bool) (x : L.Leg ν) :=
  (C.collar d).innerCollar (C.endpoints.point ν x, ⟨1/2, by constructor <;> norm_num⟩)

structure Compatible : Prop where
  endpointRows : C.endpoints.Compatible
  through (ν : Bool) :
    pullFrame (slab C.cutSurface.Y).toOpenManifold C.cut.band.f (C.links ν).w =
    pullFrame (slab C.cutSurface.Y).toOpenManifold Prod.fst (C.endpoints.endpoints ν).w
  blackboardFramed (d ν : Bool) : BlackboardFramed (C.sectorMerge d).merge (C.strand d ν)
  pairedColorings (d ν : Bool) : PairedColorings (TangleCategory.support (C.strand d ν)) (C.collarMark d ν) (L.tau d ν)
  admitsCollarMotion (d ν : Bool) : AdmitsCollarMotion (C.sectorMerge d).into (TangleCategory.support (C.strand d ν))

end SeparatingDiagram

structure DiagramEmbedding (A B : SeparatingDiagram L) where
  port : PortEmbedding A.cutSurface B.cutSurface
  embed : Manifold.Collars.OrientedEmbedding A.ambient B.ambient

namespace DiagramEmbedding

structure Compatible {A B : SeparatingDiagram L} (c : DiagramEmbedding A B) : Prop where
  band : A.cut.band.comp c.embed = c.port.inc.onCylinder.comp B.cut.band
  preimage_band_subset : c.embed.f ⁻¹' range B.cut.band.f ⊆ range A.cut.band.f
  sides (d : Bool) : MapsTo c.embed.f (range (A.side d).f) (range (B.side d).f)
  foot (ν : Bool) (x : L.Leg ν) :
    c.port.inc.f (A.endpoints.point ν x) = B.endpoints.point ν x
  pull (ν : Bool) : pullFrame _ c.embed.f (B.links ν).w = (A.links ν).w
  reach (ν : Bool) : TangleCategory.support (B.links ν).w ⊆ range c.embed.f

end DiagramEmbedding

/-- Geometric input to the single-cut page calculation. -/
structure TwoSidedComparison where
  pairings : EndpointPairings
  source : SeparatingDiagram pairings
  target : SeparatingDiagram pairings
  embed : DiagramEmbedding source target
  src : source.Compatible
  tgt : target.Compatible
  ok : embed.Compatible
  alternate : target.endpoints.Alternate

  switches (d : Bool) (x : pairings.All) : target.endpoints.atPort (pairings.turn d x) ≠ target.endpoints.atPort x

  deterministic (d : Bool) (x y : pairings.All) : source.endpoints.atPort x = source.endpoints.atPort y →
    source.endpoints.atPort (pairings.turn d x) = source.endpoints.atPort (pairings.turn d y)

  itinerary (x y : pairings.All) :
    (∀ w, target.endpoints.atPort (pairings.follow w x) = target.endpoints.atPort (pairings.follow w y)) →
      source.endpoints.atPort x = source.endpoints.atPort y

end PageCuts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Manifold.Collars.InteriorCuts Skein.SeamAction
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function

variable {L : EndpointPairings}
variable {Y Z : Manifold.Collars.OrientedManifold 2} {U V : Manifold.Collars.OrientedManifold 3}

/-- Signed-side collar condition used for making a page. -/
def PreservesSideOrientation (d : Bool) (b : OpenCollar Y.toOpenManifold U) : Prop :=
  Manifold.Orientation.PreservesOrientation (cond d (Manifold.Orientation.withOpenInterval
        Y.orientation) (Manifold.Orientation.withOpenInterval Y.orientation).neg) U.orientation
    b.innerCollar

private lemma induced_boundary_orientation (b : OpenCollar Y.toOpenManifold U)
    {e : Orientation.Field Y.toOpenManifold}
    (h : Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withOpenInterval e).neg
        U.orientation b.innerCollar) :
    Orientation.boundary b.cell.toRegionOver U.orientation = e := by
  have eq := Manifold.Orientation.positive_innerCollar b.cell.toRegionOver U.orientation
  rw [OpenCollar.innerCollar_cell] at eq
  have a :=
    (h.of_comp_left b.inj (A := Y.toOpenManifold.prod openUnitInterval)
        (B := Y.toOpenManifold.prod openUnitInterval) (f := Prod.map id id) eq).neg
  rw [AtlasOrientation.neg_neg, AtlasOrientation.neg_neg, Manifold.Orientation.withOpenInterval_eq,
      Manifold.Orientation.withOpenInterval_eq] at a
  let t : OpenUnit := ⟨1/2, by constructor <;> norm_num⟩
  exact (Manifold.Orientation.positive_of fun x =>
    (a.pointwise (x, t)).of_prod_left ((Manifold.Orientation.PreservesOrientation.identity _).pointwise _) (Y.atlas.id_local x)).uniq
      (Manifold.Orientation.PreservesOrientation.identity _)

variable {d : Bool} {b : OpenCollar Y.toOpenManifold U} {c : OpenCollar Z.toOpenManifold V}

def PreservesSideOrientation.page (h : PreservesSideOrientation d b) : BoundaryPiece Y where
  cell := { b.cell with orientation := cond d U.orientation U.orientation.neg }
  westDir := cond d U.orientation.neg U.orientation
  westEq := by
    cases d
    · exact (AtlasOrientation.neg_neg _).symm
    · exact rfl
  boundaryOrientation := by
    cases d
    · exact (Orientation.boundary_neg b.cell.toRegionOver _).trans
        (congrArg AtlasOrientation.neg (induced_boundary_orientation b h))
    · exact induced_boundary_orientation b (by rw [Manifold.Orientation.withOpenInterval_neg, AtlasOrientation.neg_neg]; exact h)

lemma PreservesSideOrientation.height_eq (h : PreservesSideOrientation d b) :
    h.page.collarMap = b.innerCollar :=
  b.innerCollar_cell

def PreservesSideOrientation.route (h : PreservesSideOrientation d b)
    (g : PreservesSideOrientation d c) {k : Manifold.Collars.OrientedEmbedding Y Z}
    (j : Manifold.Collars.OrientedEmbedding U V)
    (hm : ∀ x z t, j.f x = c.innerCollar (z, t) ↔ ∃ y, x = b.innerCollar (y, t) ∧ z = k.f y) :
    PieceEmbedding k h.page g.page where
  place := ⟨j.f, by cases d; exact j.preservesOrientation.neg; exact j.preservesOrientation, j.inj⟩
  meets x z t _ := by rw [g.height_eq,h.height_eq]; exact hm ..

private def depth (d : Bool) (x : Band) : ℝ := if d then x.val+1 else 1-x.val

private lemma depthX (d : Bool) (t : OpenUnit) : depth d (seamX d t) = t.val := by
  cases d <;> simp [depth, seamX]

lemma seamX_inj (d : Bool) : Injective (seamX d) :=
  fun _ _ h => Subtype.ext <| by rw [← depthX d,← depthX d,h]

private lemma standardCollar_pos (d : Bool) (Y : Manifold.Collars.OrientedManifold 2) :
    Manifold.Orientation.PreservesOrientation
      (cond d (Manifold.Orientation.withOpenInterval Y.orientation)
        (Manifold.Orientation.withOpenInterval Y.orientation).neg)
      (Manifold.Orientation.withBand Y.orientation)
      (Prod.map id (seamX d)) := by
  rw [Manifold.Orientation.withBand_eq, Manifold.Orientation.withOpenInterval_eq]
  cases d
  · rw [Bool.cond_false, ← Manifold.Orientation.rightFirst_neg_right]
    exact (Manifold.Orientation.PreservesOrientation.identity _).prod <| Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective
      (Manifold.Orientation.positive_pos_val.comp (Manifold.Orientation.negative_real (f := fun x => 1-x) (by fun_prop) (by simp))).negL
  · exact (Manifold.Orientation.PreservesOrientation.identity _).prod <| Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective
      (Manifold.Orientation.positive_pos_val.comp (Manifold.Orientation.positive_real (f := fun x => -1+x) (by fun_prop) (by simp)))

def standardCollar (d : Bool) (Y : Manifold.Collars.OrientedManifold 2) :
    OpenCollar Y.toOpenManifold (slab Y) where
  innerCollar := Prod.map id (seamX d)
  inj := injective_id.prodMap (seamX_inj d)
  regular := (standardCollar_pos d Y).regular
  proper a := by
    have ct : Continuous (depth d) := by
      cases d; exact continuous_const.sub continuous_subtype_val; exact continuous_subtype_val.add continuous_const
    have q : IsClosed {p : (slab Y).X | depth d p.2 ≤ a.val} :=
      isClosed_le (ct.comp continuous_snd) continuous_const
    refine Eq.mpr (congrArg (IsClosed (X := (slab Y).X)) ?_) q
    apply Set.ext; rintro ⟨y, x⟩
    constructor
    · rintro ⟨⟨z, t⟩, ht, e⟩
      rw [← e]
      change depth d (seamX d t) ≤ _
      rw [depthX]; exact ht
    · intro (hx : depth d x ≤ a.val)
      have hp : 0 < depth d x := by
        unfold depth; split <;> linarith [x.2.1, x.2.2]
      let t : OpenUnit := ⟨_, hp, hx.trans_lt a.2.2⟩
      exact ⟨(y,t),hx,Prod.ext rfl <| Subtype.ext <| by
        cases d <;> simp [t, seamX, depth]⟩

lemma standardCollar_preservesSideOrientation (d : Bool) (Y : Manifold.Collars.OrientedManifold 2) :
    PreservesSideOrientation d (standardCollar d Y) :=
  standardCollar_pos d Y

def standardPage (d : Bool) (Y : Manifold.Collars.OrientedManifold 2) : BoundaryPiece Y :=
  (standardCollar_preservesSideOrientation d Y).page

lemma standardPage_rise (d : Bool) (Y : Manifold.Collars.OrientedManifold 2) :
    (standardPage d Y).collarMap = Prod.map id (seamX d) :=
  (standardCollar_preservesSideOrientation d Y).height_eq

def PreservesEnd.toPageEmbedding {j : Manifold.Collars.OrientedEmbedding U (slab Z)}
    {k : Manifold.Collars.OrientedEmbedding Y Z}
    (h : PreservesEnd d b j k) (g : PreservesSideOrientation d b) :
    PieceEmbedding k g.page (standardPage d Z) := by
  refine g.route (standardCollar_preservesSideOrientation _ _) j ?_
  intro x z t
  change j.f x = (z, seamX d t) ↔ _
  refine ⟨fun e => ?_, by rintro ⟨y, rfl, rfl⟩; exact h.eqn ..⟩
  obtain ⟨y, rfl⟩ := h.detects x t (congrArg Prod.snd e)
  rw [h.eqn] at e
  exact ⟨y, rfl, congrArg Prod.fst e.symm⟩

lemma extendSlab_end (d : Bool) (k : Manifold.Collars.OrientedEmbedding Y Z) :
    PreservesEnd d (standardCollar d Y) k.onCylinder k where
  eqn _ _ := rfl
  detects x _ e := ⟨x.1, Prod.ext rfl e⟩

/-- The induced map of slab pages. -/
def extendSlab (d : Bool) (k : Manifold.Collars.OrientedEmbedding Y Z) :
    PieceEmbedding k (standardPage d Y) (standardPage d Z) :=
  (extendSlab_end d k).toPageEmbedding (standardCollar_preservesSideOrientation d Y)

namespace SeparatingDiagram
variable (C : SeparatingDiagram L)

lemma homes (d : Bool) : PreservesSideOrientation d (C.collar d) := by
  cases d; exact C.cut.positiveWest; exact C.cut.positiveEast

def page (d : Bool) : BoundaryPiece C.cutSurface.Y := (C.homes d).page

def sideExtension (d : Bool) :
    PieceEmbedding (C.sectorMerge d).entry.inc (C.page d) (standardPage d
        (C.sectorMerge d).mid.Y) :=
  (C.sectorMerge d).end_ok.toPageEmbedding (C.homes d)

def extendToSlab (d : Bool) :
    PieceEmbedding (C.sectorMerge d).mergedPort.plateMap (C.page d)
      (standardPage d Manifold.Collars.planeDisk) :=
  (C.sideExtension d).thenP (extendSlab d (C.sectorMerge d).sink.plateMap)

lemma meet (d : Bool) (y : C.cutSurface.Y.X) (t : OpenUnit) :
    (C.side d).f ((C.collar d).innerCollar (y, t)) = C.cut.band.f (y, signed d t) := by
  cases d; exact C.cut.meetW ..; exact C.cut.meetE ..

end SeparatingDiagram

namespace DiagramEmbedding.Compatible
variable {A B : SeparatingDiagram L} {f : DiagramEmbedding A B} (h : f.Compatible)

def step (h : f.Compatible) (d : Bool) : Manifold.Collars.OrientedEmbedding (A.U d) (B.U d) :=
  Manifold.Collars.InteriorCuts.pull ((A.side d).comp f.embed) (B.side d) fun x =>
    h.sides d (mem_range_self x)

lemma eqn (d : Bool) (x) :
    f.embed.f ((A.side d).f x) = (B.side d).f ((h.step d).f x) :=
  (pull_val ((A.side d).comp f.embed) ..).symm

include h in
lemma «over» (y) (x) :
    f.embed.f (A.cut.band.f (y, x)) = B.cut.band.f (f.port.inc.f y, x) :=
  congrArg (fun p => p.f (y, x)) h.band

def pageMap (h : f.Compatible) (d : Bool) :
    PieceEmbedding f.port.inc (A.page d) (B.page d) := by
  refine (A.homes d).route (B.homes d) (h.step d) ?_
  intro x z t
  rw [← (B.side d).inj.eq_iff, ← eqn, B.meet]
  constructor
  · intro e
    obtain ⟨⟨y, u⟩, a⟩ := h.preimage_band_subset (a := (A.side d).f x) ⟨_, e.symm⟩
    rw [← a, h.over] at e
    obtain ⟨e1, e2⟩ := Prod.mk.inj (B.cut.band.inj e)
    exact ⟨y, (A.side d).inj (by rw [A.meet, ← a, e2]), e1.symm⟩
  · rintro ⟨y, rfl, rfl⟩
    rw [A.meet, h.over]

def collarMap (h : f.Compatible) : CutEmbedding f.port.inc A.cut.span B.cut.span where
  west := h.pageMap false
  east := h.pageMap true
  place := f.embed
  left := h.eqn false
  right := h.eqn true

end DiagramEmbedding.Compatible

end PageCuts

end

end OAI.Geometry.ExoticSphere
