import OAI.Geometry.Manifold.Collars.OpenCollars
import OAI.Geometry.Manifold.Collars.OrientedCuts

/-!
An oriented cutting surface determines the boundary conventions for each adjacent chamber.
-/

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting

variable {Y Y' Y'' : Manifold.Collars.OrientedManifold 2}

def width : OpenUnit := ⟨3/4, by constructor <;> norm_num⟩

structure BoundaryPiece (Y : Manifold.Collars.OrientedManifold 2) where
  cell : Manifold.Collars.OrientedBody Y.toOpenManifold
  boundaryOrientation : Orientation.boundary cell.toRegionOver cell.orientation = Y.orientation.neg
  westDir : Orientation.Field cell.manifold.inner.domain
  westEq : westDir = cell.orientation.neg

namespace BoundaryPiece

def neg (P : BoundaryPiece Y) : Manifold.Collars.OrientedBody Y.toOpenManifold :=
  { P.cell with orientation := P.westDir }

abbrev chamber (P : BoundaryPiece Y) : Manifold.Collars.CollaredPiece 2 :=
  ⟨_, P.cell⟩

abbrev inside (P : BoundaryPiece Y) : Manifold.Collars.OrientedManifold 3 :=
  P.chamber.inside

abbrev collarMap (P : BoundaryPiece Y) : Y.X × OpenUnit → P.inside.X :=
  P.cell.manifold.innerCollar

abbrev negChamber (P : BoundaryPiece Y) : Manifold.Collars.CollaredPiece 2 :=
  ⟨_, P.neg⟩

abbrev negInside (P : BoundaryPiece Y) : Manifold.Collars.OrientedManifold 3 :=
  P.negChamber.inside

theorem neg_eq (P : BoundaryPiece Y) : P.neg = P.cell.neg := by
  unfold neg
  rw [P.westEq]
  rfl

theorem west_boundaryOrientation (P : BoundaryPiece Y) :
    Orientation.boundary P.neg.toRegionOver P.neg.orientation = Y.orientation := by
  change Orientation.boundary P.cell.toRegionOver P.westDir = _
  rw [P.westEq, Orientation.boundary_neg, P.boundaryOrientation, AtlasOrientation.neg_neg]

theorem positive (P : BoundaryPiece Y) :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withOpenInterval Y.orientation)
      P.inside.orientation P.collarMap := by
  have h := Manifold.Orientation.positive_innerCollar P.cell.toRegionOver P.cell.orientation
  rw [P.boundaryOrientation, Manifold.Orientation.withOpenInterval_neg,
      AtlasOrientation.neg_neg] at h
  exact h

def ofEast (A : Manifold.Collars.OrientedBody Y.toOpenManifold)
    (h : Orientation.boundary A.toRegionOver A.orientation = Y.orientation.neg) : BoundaryPiece Y :=
  ⟨A, h, A.orientation.neg, rfl⟩

def ofWest (B : Manifold.Collars.OrientedBody Y.toOpenManifold)
    (h : Orientation.boundary B.toRegionOver B.orientation = Y.orientation) : BoundaryPiece Y :=
  ⟨B.neg, (Orientation.boundary_neg B.toRegionOver B.orientation).trans
      (congrArg AtlasOrientation.neg h),
    B.orientation, (AtlasOrientation.neg_neg B.orientation).symm⟩

theorem eq_ofEast (P : BoundaryPiece Y) : P = ofEast P.cell P.boundaryOrientation := by
  cases P with
  | mk _ _ _ h => cases h; rfl

@[elab_as_elim]
def casesEast {motive : BoundaryPiece Y → Sort*} (P : BoundaryPiece Y)
    (ofEast : ∀ A h, motive (ofEast A h)) : motive P := by
  rw [P.eq_ofEast]
  exact ofEast P.cell P.boundaryOrientation

theorem ext {P Q : BoundaryPiece Y} (e : P.cell = Q.cell) : P = Q := by
  cases P using casesEast
  cases Q using casesEast
  cases e
  rfl

theorem ext_west {P Q : BoundaryPiece Y} (e : P.neg = Q.neg) : P = Q := by
  have h (p : BoundaryPiece Y) : p.neg.neg = p.cell := by
    rw [p.neg_eq]
    change { p.cell with orientation := p.cell.orientation.neg.neg } = _
    rw [AtlasOrientation.neg_neg]
  apply ext
  rw [← h, ← h, e]

end BoundaryPiece

/-- Gluing the west and east. -/
structure Cutting (P Q : BoundaryPiece Y) where
  whole : Manifold.Collars.OrientedManifold 3
  split : Manifold.Collars.OrientedCut whole P.neg Q.cell

variable {P Q : BoundaryPiece Y} {P' Q' : BoundaryPiece Y'} {P'' Q'' : BoundaryPiece Y''}

/-- Map on interiors, cartesian to width `d`. -/
structure PieceEmbeddingAt (d : OpenUnit) (k : Manifold.Collars.OrientedEmbedding Y Y')
    (P : BoundaryPiece Y) (P' : BoundaryPiece Y') where
  place : Manifold.Collars.OrientedEmbedding P.inside P'.inside
  meets (x y' t) : t < d →
    (place.f x = P'.collarMap (y', t) ↔ ∃ y, x = P.collarMap (y, t) ∧ y' = k.f y)

/-- Map on interiors, cartesian to default `width`. -/
abbrev PieceEmbedding := @PieceEmbeddingAt Y Y' width

variable {d : OpenUnit} {k : Manifold.Collars.OrientedEmbedding Y Y'}
  {l : Manifold.Collars.OrientedEmbedding Y' Y''}

namespace PieceEmbeddingAt

theorem map_collar (u : PieceEmbeddingAt d k P P') (y t) (ht : t < d) :
    u.place.f (P.collarMap (y, t)) = P'.collarMap (k.f y, t) :=
  (u.meets _ _ _ ht).mpr ⟨y, rfl, rfl⟩

def west (u : PieceEmbeddingAt d k P P') :
    Manifold.Collars.OrientedEmbedding P.negInside P'.negInside where
  f := u.place.f
  inj := u.place.inj
  preservesOrientation := by
    change Manifold.Orientation.PreservesOrientation P.westDir P'.westDir _
    rw [P.westEq, P'.westEq]
    exact u.place.preservesOrientation.neg

def mkWest (m : Manifold.Collars.OrientedEmbedding P.negInside P'.negInside)
    (meets : ∀ x y' t, t < d →
      (m.f x = P'.collarMap (y', t) ↔ ∃ y, x = P.collarMap (y, t) ∧ y' = k.f y)) :
    PieceEmbeddingAt d k P P' where
  place := ⟨m.f, by
    have h := m.preservesOrientation.neg
    change Manifold.Orientation.PreservesOrientation P.westDir.neg P'.westDir.neg _ at h
    rw [P.westEq, P'.westEq, AtlasOrientation.neg_neg, AtlasOrientation.neg_neg] at h
    exact h, m.inj⟩
  meets := meets

theorem ext {u u' : PieceEmbeddingAt d k P P'} (h : u.place.f = u'.place.f) : u = u' := by
  cases u; cases u'; cases Manifold.Collars.OrientedEmbedding.ext_fun h; rfl

def refl (P : BoundaryPiece Y) : PieceEmbeddingAt d (.refl Y) P P where
  place := .refl _
  meets x y _ _ := ⟨fun h => ⟨y, h, rfl⟩, by rintro ⟨y, rfl, rfl⟩; rfl⟩

def thenP (u : PieceEmbeddingAt d k P P') (v : PieceEmbeddingAt d l P' P'') :
    PieceEmbeddingAt d (k.comp l) P P'' where
  place := u.place.comp v.place
  meets x z t ht := by
    change v.place.f _ = _ ↔ _
    rw [v.meets _ _ _ ht]
    constructor
    · rintro ⟨z', e, rfl⟩
      obtain ⟨y, rfl, rfl⟩ := (u.meets _ _ _ ht).mp e
      exact ⟨y, rfl, rfl⟩
    · rintro ⟨y, rfl, rfl⟩
      exact ⟨_, u.map_collar y t ht, rfl⟩

end PieceEmbeddingAt

/-- Map of gluings. -/
structure CutEmbeddingAt (d : OpenUnit) (k : Manifold.Collars.OrientedEmbedding Y Y')
    (S : Cutting P Q) (T : Cutting P' Q') where
  west : PieceEmbeddingAt d k P P'
  east : PieceEmbeddingAt d k Q Q'
  place : Manifold.Collars.OrientedEmbedding S.whole T.whole
  left (x) : place.f (S.split.left.f x) = T.split.left.f (west.place.f x)
  right (x) : place.f (S.split.right.f x) = T.split.right.f (east.place.f x)

/-- `CutEmbedding` to default `width`. -/
abbrev CutEmbedding := @CutEmbeddingAt Y Y' P Q P' Q' width

variable {S : Cutting P Q} {T : Cutting P' Q'} {U : Cutting P'' Q''}

namespace CutEmbeddingAt

theorem ext {w w' : CutEmbeddingAt d k S T} (h : w.place.f = w'.place.f) : w = w' := by
  have l : w.west = w'.west := PieceEmbeddingAt.ext <| funext fun x => T.split.left.inj <| by
    rw [← w.left, ← w'.left, h]
  have r : w.east = w'.east := PieceEmbeddingAt.ext <| funext fun x => T.split.right.inj <| by
    rw [← w.right, ← w'.right, h]
  cases w; cases w'; cases l; cases r; cases Manifold.Collars.OrientedEmbedding.ext_fun h; rfl

end CutEmbeddingAt

end

end OAI.Geometry.Skein.SeamAction

/-! ## Sides of a span -/

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Set Filter Function _root_.Topology
open Manifold.Collars.InteriorCuts

variable {Y Y' : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}
  {P' Q' : BoundaryPiece Y'} {d : OpenUnit} {k : Manifold.Collars.OrientedEmbedding Y Y'}

def BoundaryPiece.sideCell (P : BoundaryPiece Y) (b : Bool) :
    Manifold.Collars.OrientedBody Y.toOpenManifold :=
  { P.cell with orientation := cond b P.cell.orientation P.westDir }

abbrev BoundaryPiece.sideChamber (P : BoundaryPiece Y) (b : Bool) :
    Manifold.Collars.CollaredPiece 2 :=
  ⟨_, P.sideCell b⟩

def PieceEmbeddingAt.side (u : PieceEmbeddingAt d k P P') (b : Bool) :
    Manifold.Collars.OrientedEmbedding (P.sideChamber b).inside (P'.sideChamber b).inside where
  f := u.place.f
  inj := u.place.inj
  preservesOrientation := by
    cases b
    · exact u.west.preservesOrientation
    · exact u.place.preservesOrientation

def signed (b : Bool) (t : OpenUnit) : Band :=
  cond b (Band.pos (toHalf t)) (Band.neg (toHalf t))

theorem abs_signed (b : Bool) (t : OpenUnit) :
    |(signed b t).val| = t.val := by
  cases b
  · exact (abs_neg _).trans (abs_of_pos t.property.1)
  · exact abs_of_pos t.property.1

theorem signed_cases (t : Band) : t = 0 ∨ ∃ b d, t = signed b d := by
  rcases lt_trichotomy 0 t.val with h|h|h
  · exact .inr ⟨true, ⟨t.val, h, t.2.2⟩, rfl⟩
  · exact .inl (Subtype.ext h.symm)
  · exact .inr ⟨false, ⟨-t.val, neg_pos.mpr h, neg_lt.mp t.2.1⟩,
      Subtype.ext (neg_neg _).symm⟩

namespace Cutting

variable (S : Cutting P Q)

def boundaryPiece (_S : Cutting P Q) (b : Bool) := cond b Q P

def insert :
    (b : Bool) → Manifold.Collars.OrientedEmbedding ((S.boundaryPiece b).sideChamber b).inside
      S.whole
  | true => S.split.right
  | false => S.split.left

private theorem proper (d : Half) :
    IsClosed (S.split.tube '' {a | |a.2.val| ≤ d.val}) := by
  convert (S.split.bicollar.properNeg d).union (S.split.bicollar.properPos d) using 1
  ext z
  constructor
  · rintro ⟨⟨x, t⟩, h, rfl⟩
    have ⟨hn,hp⟩ := abs_le.mp (show |t.val| ≤ d.val from h)
    rcases Band.pos_or_neg t with ⟨u,rfl⟩ | ⟨u,rfl⟩
    · exact Or.inr ⟨(x, u), hp, rfl⟩
    · exact Or.inl ⟨(x, u), neg_le_neg_iff.mp hn, rfl⟩
  · rintro (⟨⟨x,t⟩,h,rfl⟩|⟨⟨x,t⟩,h,rfl⟩)
    · exact ⟨(x,Band.neg t),show |-t.val| ≤ d.val by
        rwa [abs_neg, abs_of_nonneg t.2.1], rfl⟩
    · exact ⟨(x,Band.pos t),show |t.val| ≤ d.val by
        rwa [abs_of_nonneg t.2.1], rfl⟩

def splittingData : OrientedBicollar Y S.whole where
  band :=
    { f := S.split.tube
      preservesOrientation := by
        have h := S.split.pos_run
        rw [P.west_boundaryOrientation] at h
        exact h
      inj := S.split.isOpenEmbedding_tube.injective }
  proper := S.proper

theorem insert_collarMap (b x t) :
    (S.insert b).f ((S.boundaryPiece b).collarMap (x, t)) = S.split.tube (x, signed b t) := by
  cases b
  · exact S.split.left_innerCollar x t
  · exact S.split.right_innerCollar x t

theorem heart_not (b x) : S.splittingData.midsection x ∉ range (S.insert b).f := by
  cases b
  · exact fun h => lt_irrefl (0 : ℝ) ((S.split.run_left x 0).mp h)
  · exact fun h => lt_irrefl (0 : ℝ) ((S.split.run_right x 0).mp h)

theorem cover (z : S.whole.X) :
    z ∈ range S.splittingData.midsection ∨ ∃ b, z ∈ range (S.insert b).f := by
  by_cases hi : z ∈ range S.split.i
  · by_cases hj : z ∈ range S.split.j
    · obtain ⟨x, rfl⟩ := hi
      obtain ⟨y, e⟩ := hj
      obtain ⟨a, rfl, _⟩ := (S.split.pushout.eq_iff _ _).mp e.symm
      exact .inl ⟨a, S.split.tube_zero a⟩
    · exact .inr ⟨false, by change z ∈ range S.split.left.f; rw [S.split.left_range]; exact hj⟩
  · exact .inr ⟨true, by change z ∈ range S.split.right.f; rw [S.split.right_range]; exact hi⟩

theorem lr : Disjoint (range S.split.left.f) (range S.split.right.f) := by
  rw [disjoint_left, S.split.left_range, S.split.right_range]
  intro z h k
  exact (S.split.pushout.onto z).elim k h

theorem same_side {b b'} {x y} (h : (S.insert b).f x = (S.insert b').f y) : b = b' := by
  cases b <;> cases b'
  · rfl
  · exact (disjoint_left.mp S.lr (mem_range_self x) ⟨y, h.symm⟩).elim
  · exact (disjoint_left.mp S.lr (mem_range_self y) ⟨x, h⟩).elim
  · rfl

theorem insert_run {b z x t} (h : (S.insert b).f z = S.split.tube (x, t)) :
    ∃ u, t = signed b u ∧ z = (S.boundaryPiece b).collarMap (x, u) := by
  rcases signed_cases t with rfl | ⟨b',u,rfl⟩
  · exact (S.heart_not b x ⟨z, h⟩).elim
  rw [← S.insert_collarMap] at h
  obtain rfl := S.same_side h
  exact ⟨u, rfl, (S.insert b).inj h⟩

end Cutting

namespace CutEmbeddingAt

variable {S : Cutting P Q} {T : Cutting P' Q'} (w : CutEmbeddingAt d k S T)

def pieceEmbedding (w : CutEmbeddingAt d k S T) :
    (b : Bool) → PieceEmbeddingAt d k (S.boundaryPiece b) (T.boundaryPiece b)
  | true => w.east
  | false => w.west

theorem insert (b z) :
    w.place.f ((S.insert b).f z) = (T.insert b).f ((w.pieceEmbedding b).place.f z) := by
  cases b
  · exact w.left z
  · exact w.right z

private theorem run_punctured (x) (t : Band) (h : |t.val| < d.val) (ht : t ≠ 0) :
    w.place.f (S.split.tube (x, t)) = T.split.tube (k.f x, t) := by
  obtain ⟨b, u, rfl⟩ := (signed_cases t).resolve_left ht
  rw [abs_signed] at h
  rw [← S.insert_collarMap, w.insert, (w.pieceEmbedding b).map_collar _ _ h, T.insert_collarMap]

theorem heart (x) :
    w.place.f (S.splittingData.midsection x) = T.splittingData.midsection (k.f x) := by
  have hs : Tendsto (fun t => w.place.f (S.split.tube (x, t))) (𝓝[≠] (0 : Band))
      (𝓝 (w.place.f (S.splittingData.midsection x))) :=
    ((w.place.embedding.continuous.comp S.split.isOpenEmbedding_tube.continuous).comp
      (continuous_const.prodMk continuous_id)).continuousWithinAt
  have ht : Tendsto (fun t => T.split.tube (k.f x, t)) (𝓝[≠] (0 : Band))
      (𝓝 (T.splittingData.midsection (k.f x))) :=
    (T.split.isOpenEmbedding_tube.continuous.comp (continuous_const.prodMk continuous_id)).continuousWithinAt
  refine tendsto_nhds_unique (hs.congr' ?_) ht
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds <|
      continuous_subtype_val.abs.continuousAt.eventually
        (eventually_lt_nhds (show |(0:Band).val| < d.val by
          change |(0:ℝ)| < d.val
          rw [abs_zero]
          exact d.property.1)), self_mem_nhdsWithin]
    with t h ht
  exact w.run_punctured _ _ h ht

theorem run (x) (t : Band) (h : |t.val| < d.val) :
    w.place.f (S.split.tube (x, t)) = T.split.tube (k.f x, t) := by
  by_cases ht : t = 0
  · subst t; exact w.heart x
  · exact w.run_punctured x t h ht

theorem meets (z x') (t : Band) (h : |t.val| < d.val) :
    w.place.f z = T.split.tube (x', t) ↔ ∃ x, z = S.split.tube (x, t) ∧ x' = k.f x := by
  refine ⟨?_, by rintro ⟨x, rfl, rfl⟩; exact w.run x t h⟩
  rcases S.cover z with ⟨x,rfl⟩|⟨b,y,rfl⟩
  · rw [w.heart]
    intro e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (T.split.isOpenEmbedding_tube.injective e)
    exact ⟨x, rfl, rfl⟩
  rw [w.insert]
  intro e
  obtain ⟨u, rfl, ey⟩ := T.insert_run e
  rw [abs_signed] at h
  obtain ⟨x, rfl, rfl⟩ := ((w.pieceEmbedding b).meets _ _ _ h).mp ey
  exact ⟨x, S.insert_collarMap _ _ _, rfl⟩

end CutEmbeddingAt

end

end OAI.Geometry.Skein.SeamAction
