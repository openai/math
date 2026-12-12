import OAI.Geometry.Skein.Sector.CorePair
import OAI.Geometry.Skein.Sector.CutIndependence

/-!
Relate angular sectors to radial coordinates in the four-ball and choose an orientation-compatible
chart of the solid torus.
-/

/-! Unlifted angular windows and join geometry. -/

namespace OAI.Geometry.Skein.Sector.Meridian

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut SeparatingCut.Phases Region Arc
open scoped Arc

/-- Unlifted compact link on a single `OpenSolidTorus` slice. -/
@[ext] structure BoundaryLink (R : ℝ) where
  link : FramedSubmanifold SolidTorusModel OpenSolidTorus 1
  support_subset : link.support ⊆ openTube R
  closed : IsClosed link.support

variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} (h : R < 1) {s : Arc}
namespace BoundaryLink
variable (E D : BoundaryLink R)

lemma compact : IsCompact E.link.support :=
  (compact_closedTube _).of_isClosed_subset E.closed (E.support_subset.trans
      (openTube_subset_closedTube R))

def torusSheet (T : FramedTube S.X) := (Shape.productLink E.link).pushforward (standard T)

lemma read_frame {v : torusProduct} (h : v ∈ (standard T).source) (p : torusProductModel) :
    (E.torusSheet T).frame (standard T v) ((standard T).tangent v p) = E.link.frame v.2 p.2 :=
  (Shape.productLink E.link).pushforward_frame_apply _ h p

lemma read_angle {v} (h : v ∈ (s.path T).source) (p : ℝ × SolidTorusModel) :
    (E.torusSheet T).frame (s.path T v) ((s.path T).tangent v p) = E.link.frame
      (v : ℝ × OpenSolidTorus).2 p.2 := by
  let c := ProductCharts.prod (Arc.chart s.mid) (refl SolidTorusModel OpenSolidTorus)
  change (E.torusSheet T).frame (standard T (c v)) _ = _
  rw [Arc.path, tangent_trans _ _ h, ContinuousLinearMap.comp_apply]
  change (E.torusSheet T).frame (standard T (c v)) ((standard T).tangent _ (c.tangent v p)) = _
  rw [E.read_frame]; swap; exact h.2
  unfold c
  rw [ProductCharts.tangent_prod _ _ h.1, tangent_refl]; rfl

lemma mem_support_iff {v : torusProduct} (h : v ∈ (standard T).source) :
    standard T v ∈ (E.torusSheet T).support ↔ v.2 ∈ E.link.support :=
  (Shape.productLink E.link).mem_pushforward_apply _ h

include h
lemma support : (E.torusSheet T).support = standard T '' (univ ×ˢ E.link.support) := by
  ext x; constructor
  · rintro ⟨v, ⟨_, k⟩, rfl⟩; exact mem_image_of_mem _ ⟨trivial, k⟩
  rintro ⟨y, p, rfl⟩; exact (E.mem_support_iff (product_subset_source T h ⟨trivial, openTube_subset_closedTube _ (E.support_subset p.2)⟩)).2 p.2

lemma compact_torusSheet : IsCompact (E.torusSheet T).support := by
  rw [E.support h]; exact (isCompact_univ.prod E.compact).image_of_continuousOn ((standard T).continuousOn.mono
    ((Set.prod_mono Subset.rfl (E.support_subset.trans (openTube_subset_closedTube R))).trans (product_subset_source T h)))

omit h in
lemma support_subset_openRegion : (E.torusSheet T).support ⊆ openRegion T R := by
  rw [openRegion_eq_image]; rintro _ ⟨v, ⟨a, k⟩, rfl⟩; exact mem_image_of_mem _ ⟨trivial, E.support_subset k⟩

lemma frame_vanishes {x} (g : x ∉ openRegion T R) : (E.torusSheet T).frame =ᶠ[𝓝 x] 0 := by
  filter_upwards [(E.compact_torusSheet h).isClosed.isOpen_compl.mem_nhds
      (mt (fun t => E.support_subset_openRegion t) g : x ∈ (E.torusSheet T).supportᶜ)] with y i
  exact (E.torusSheet T).frame_zero_off_support _ i

variable (T s)

open Classical in
/-- Angular window with raw link ends. -/
def sector : Region S where
  carrier := s.closedSector T R
  freeRegion := s.openSector T R
  closed := (s.isCompact_closedSector T h).isClosed
  freeRegion_open := s.isOpen_openSector T h
  freeRegion_subset := s.openSector_subset_closedSector T
  boundaryFrame x := if faceAngle T x = s.endL then (E.torusSheet T).frame else
    if faceAngle T x = s.endR then (D.torusSheet T).frame else 0
  boundaryPhase := 1

lemma frame_left {x} (g : faceAngle T x = s.endL) :
    (sector T h s E D).boundaryFrame x = (E.torusSheet T).frame :=
  ite_eq_left g

lemma frame_right {x} (g : faceAngle T x = s.endR) :
    (sector T h s E D).boundaryFrame x = (D.torusSheet T).frame := by
  simp [sector, g, s.endL_ne_endR.symm]

lemma boundaryFrame_vanishes {x} (g : x ∉ openRegion T R) :
    (sector T h s E D).boundaryFrame x =ᶠ[𝓝 x] 0 := by
  unfold sector; dsimp only
  split; exact E.frame_vanishes h g
  split; exact D.frame_vanishes h g
  exact EventuallyEq.rfl

end BoundaryLink

end

end OAI.Geometry.Skein.Sector.Meridian

namespace OAI.Geometry.Skein.Sector.Meridian

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut SeparatingCut.Phases Region Arc BoundaryLink
open scoped Arc
variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} (h : R < 1)
variable {a b c u v : Arc} {E D F : BoundaryLink R}

namespace Arc.Completes
variable (k : u.Completes v)
include k

lemma gluing : (sector T h v D E).Gluing (sector T h u E D) (tubeRegion T R h) := by
  apply Gluing.rev (A := sector T h u E D) (B := sector T h v D E); constructor
  · change closedRegion T R = closedSector T u R ∪ closedSector T v R; ext x
    exact ⟨fun h' => (k.mem_closed_union (faceAngle T x)).elim
        (fun i => Or.inl ((mem_closedSector T h u).2 ⟨h', i⟩))
      (fun i => Or.inr ((mem_closedSector T h v).2 ⟨h', i⟩)), fun x => x.elim (u.closedSector_subset_closedRegion T ·) (v.closedSector_subset_closedRegion T ·)⟩
  · exact u.openSector_subset_openRegion T
  · exact v.openSector_subset_openRegion T
  · intro x t; exact ⟨t.1, fun e => k.not_mem_left ((mem_closedSector T h u).1 t.1).2 ((mem_closedSector T h v).1 t.2).2 ((mem_openSector T h u).1 e).2⟩
  · intro x t; exact ⟨t.2, fun e => k.not_mem_right ((mem_closedSector T h u).1 t.1).2 ((mem_closedSector T h v).1 t.2).2 ((mem_openSector T h v).1 e).2⟩
  · intro x t
    have p := ((mem_closedSector T h u).1 t.1).2
    rcases u.eq_endpoint p (k.not_mem_left p ((mem_closedSector T h v).1 t.2).2) with a|a
    · rw [BoundaryLink.frame_left T h u E D a, BoundaryLink.frame_right T h v D E
          (a.trans k.closes)]
    · rw [BoundaryLink.frame_right T h u E D a, BoundaryLink.frame_left T h v D E
          (a.trans k.ends_meet)]
  · exact fun _ _ => EventuallyEq.rfl
  · exact fun x => ⟨fun p => (BoundaryLink.boundaryFrame_vanishes T h u E D p.1.2).symm,
        fun p => (BoundaryLink.boundaryFrame_vanishes T h v D E p.1.2).symm⟩
  · exact fun _ => ⟨fun _ => EventuallyEq.rfl, fun _ => EventuallyEq.rfl⟩

lemma open_union_iff {x : Circle} : x ∈ u.openArc ∪ v.openArc ↔ x ≠ u.endL ∧ x ≠ u.endR := by
  constructor
  · rintro (p|p)
    · exact ⟨fun i => u.endL_notMem_openArc (i ▸ p), fun i => u.endR_notMem_openArc (i ▸ p)⟩
    rw [k.closes, k.ends_meet]; exact ⟨fun i => v.endR_notMem_openArc (i ▸ p), fun i => v.endL_notMem_openArc (i ▸ p)⟩
  rintro ⟨p, q⟩
  have f (j : Arc) (s : x ∈ j.closedArc) (p : x ≠ endL j) (q : x ≠ endR j) :=
    Classical.byContradiction (fun i => q ((eq_endpoint j s i).resolve_left p))
  exact (k.mem_closed_union x).imp (fun e => f u e p q) (fun e => f v e (k.ends_meet ▸ q)
      (k.closes ▸ p))

end Arc.Completes

/-- The solid slice at a cutting angle. -/
def meridian (T : FramedTube S.X) (R : ℝ) (r : Circle) : Set S.X :=
  closedRegion T R ∩ (faceAngle T ⁻¹' {r})

lemma mem_sector_boundary (s : Arc) (x : S.X) (j : x ∈ meridian T R s.endL ∪ meridian T R s.endR) :
    x ∈ (sector T h s E D).edge := by
  have p := mem_closedSector (x := x) T h s
  have q := mem_openSector (x := x) T h s
  rcases j with a|b
  · have t : faceAngle T x = s.endL := a.2
    exact ⟨p.mpr ⟨a.1, t.symm ▸ s.endL_mem_closedArc⟩, fun i => s.endL_notMem_openArc
        (t ▸ (q.1 i).2)⟩
  have t : faceAngle T x = s.endR := b.2
  exact ⟨p.mpr ⟨b.1, t.symm ▸ s.endR_mem_closedArc⟩, fun i => s.endR_notMem_openArc (t ▸ (q.1 i).2)⟩

lemma boundary_subset_meridians {x} (p : x ∈ (sector T h u E D).edge) (a : x ∈ openRegion T R) :
    x ∈ meridian T R u.endL ∪ meridian T R u.endR := by
  obtain ⟨j, b⟩ := (mem_closedSector T h u).mp p.1
  exact (u.eq_endpoint b (fun t => p.2 ((mem_openSector T h u).mpr ⟨a, t⟩))).imp (fun i => ⟨j, i⟩)
    (fun i => ⟨j, i⟩)

include h in
lemma openRegion_diff_meridians (c : a.Completes b) : openSector T b R ∪ openSector T a R =
    openRegion T R \ (meridian T R a.endL ∪ meridian T R a.endR) := by
  ext x; simp only [mem_union, mem_openSector T h, ← and_or_left, meridian, mem_inter_iff, Set.mem_sdiff,
    mem_preimage, mem_singleton_iff]
  apply and_congr_right; intro p
  rw [or_comm (a := faceAngle T x ∈ b.openArc), show _ ∨ _ ↔ _ from c.open_union_iff]
  simp only [openRegion_subset T R p, true_and, not_or]

def AvoidsMeridian {C : Region S} (T : FramedTube S.X) (R : ℝ) (r : Circle)
    (F : Region.Filling C) :=
  Disjoint (bodies F.slots) (meridian T R r)

def HasBoundaryGerm (T : FramedTube S.X) (r : Circle) (t : FramedSubmanifold AmbientSpace S.X 2)
    (a : BoundaryLink R) :=
  ∀ x ∈ meridian T R r, t.frame =ᶠ[𝓝 x] (a.torusSheet T).frame

structure ParallelNear (r : Circle) (F : Region.Filling (tubeRegion T R h)) (a : BoundaryLink R) :
    Prop where
  avoids : AvoidsMeridian T R r F
  germ : HasBoundaryGerm T r F.sheet a

lemma splits_at_angles (c : u.Completes v) (F : Region.Filling (tubeRegion T R h)) :
    (c.gluing h (E := E) (D := D)).SplitsAlong F ↔ ParallelNear h u.endL F E ∧
      ParallelNear h u.endR F D := by
  constructor
  · intro t
    have e :=
      Set.disjoint_union_right.mp (show Disjoint (bodies F.slots) (meridian T R u.endL ∪
            meridian T R u.endR) from
      Set.disjoint_left.mpr fun x j => (show x∈ openRegion T R \ (meridian T R u.endL ∪ meridian T R u.endR) by rw [← openRegion_diff_meridians h c]; exact t.avoids_cut j).2)
    refine ⟨⟨e.1, fun x d => ?_⟩, ⟨e.2, fun x d => ?_⟩⟩
    · rw [← BoundaryLink.frame_left T h u E D d.2]; exact t.right_boundary x (mem_sector_boundary h _ _ (Or.inl d))
    rw [← BoundaryLink.frame_right T h u E D d.2]; exact t.right_boundary x (mem_sector_boundary h _ _ (Or.inr d))
  rintro ⟨p, q⟩
  have a {s : Arc} {x} {e d} (i : x ∈ (sector T h s e d).edge)
      (p : ParallelNear h s.endL F e) (q : ParallelNear h s.endR F d) : F.frame=ᶠ[𝓝 x] (sector T h s e d).boundaryFrame x := by
    by_cases k : x ∈ openRegion T R
    · rcases boundary_subset_meridians h i k with m|m
      · rw [BoundaryLink.frame_left T h s e d m.2]; exact p.germ _ m
      rw [BoundaryLink.frame_right T h s e d m.2]; exact q.germ _ m
    exact (F.collar x ⟨s.closedSector_subset_closedRegion T i.1, k⟩).trans
      (BoundaryLink.boundaryFrame_vanishes T h s e d k).symm
  refine ⟨?_, fun _ m => a m (c.ends_meet ▸ q) (c.closes ▸ p), fun _ k => a k p q⟩
  intro x k
  change x ∈ openSector T v R ∪ openSector T u R
  rw [openRegion_diff_meridians h c]; exact ⟨F.bodies k, Set.disjoint_left.mp (Set.disjoint_union_right.mpr ⟨p.avoids, q.avoids⟩) k⟩

include h
lemma boundaryGerm_unique {x C} (p : HasBoundaryGerm T x C E) (q : HasBoundaryGerm T x C D) :
    E = D := by
  apply BoundaryLink.ext; apply FramedSubmanifold.ext_frame _ _; funext y
  by_cases j : y ∈ closedTube R
  · have u := product_subset_source T h (show (x, y) ∈ univ ×ˢ closedTube _ from ⟨trivial, j⟩)
    have v : standard T (x, y) ∈ meridian T R x :=
      ⟨(mem_closedRegion_iff T h u).mpr j, faceAngle_standard T u⟩
    have a := ((p _ v).symm.trans (q _ v)).self_of_nhds
    apply DFunLike.ext; intro m
    exact ((E.read_frame u ((0 : Euclidean 1), m)).symm.trans
      ((DFunLike.congr_fun a _).trans (D.read_frame u ((0 : Euclidean 1), m))))
  exact (E.link.frame_zero_off_support y fun k => j (openTube_subset_closedTube _
        (E.support_subset k))).trans
    (D.link.frame_zero_off_support y fun k => j (openTube_subset_closedTube _ (D.support_subset k))).symm

end

end OAI.Geometry.Skein.Sector.Meridian

/-! Associative / cyclic checks for a pairing. -/

namespace OAI.Geometry.Skein.Sector.Meridian

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut SeparatingCut.Phases Region Arc BoundaryLink
open scoped Arc
variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} (h : R < 1)
variable {a b c u v : Arc} {E D F : BoundaryLink R}

namespace Arc

structure Concatenates (a b c : Arc) : Prop where
  join : a.hi = b.lo
  start : a.lo = c.lo
  close : b.hi = c.hi

namespace Concatenates
variable (e : Concatenates a b c)
include e
lemma ends_meet : a.endR = b.endL := congrArg Circle.exp e.join

lemma left_end_eq : a.endL = c.endL := congrArg Circle.exp e.start

lemma right_end_eq : b.endR = c.endR := congrArg Circle.exp e.close

lemma upper_lt : a.hi < c.hi := e.join ▸ e.close ▸ b.pos

lemma lower_lt : c.lo < b.lo := e.start ▸ e.join ▸ a.pos

lemma left_subset : a.extent ⊆ c.extent := Icc_subset_Icc e.start.ge e.upper_lt.le

lemma right_subset : b.extent ⊆ c.extent := Icc_subset_Icc e.lower_lt.le e.close.le

lemma left_open : a.interiorInterval ⊆ c.interiorInterval := Ioo_subset_Ioo e.start.ge e.upper_lt.le

lemma right_open : b.interiorInterval ⊆ c.interiorInterval :=
  Ioo_subset_Ioo e.lower_lt.le e.close.le

lemma closedArc_union : c.closedArc = b.closedArc ∪ a.closedArc := by
  rw [union_comm]; unfold Arc.closedArc; rw [← image_union]
  apply congrArg (Circle.exp '' ·); rw [extent, extent, extent, ← e.close, e.start, e.join]
  exact (Icc_union_Icc_eq_Icc e.lower_lt.le b.pos.le).symm

lemma openArc_union {x : Circle} : x ∈ b.openArc ∪ a.openArc ↔ x ∈ c.openArc ∧ x ≠ a.endR := by
  constructor
  · rintro (p|p)
    · exact ⟨image_mono e.right_open p, fun t => b.endL_notMem_openArc ((t.trans e.ends_meet) ▸ p)⟩
    exact ⟨image_mono e.left_open p, fun i => a.endR_notMem_openArc (i ▸ p)⟩
  rintro ⟨⟨k, i, rfl⟩, p⟩
  rcases lt_or_gt_of_ne (show k ≠ a.hi from fun g=> p (congrArg _ g)) with u|u
  · exact Or.inr (mem_image_of_mem _ (show k ∈ a.interiorInterval from ⟨e.start ▸ i.1, u⟩))
  exact Or.inl (mem_image_of_mem _ (show k ∈ b.interiorInterval from ⟨e.join ▸ u, e.close ▸ i.2⟩))

lemma eq_middle_end {x : Circle} (p : x ∈ a.closedArc) (q : x ∈ b.closedArc) : x = a.endR := by
  obtain ⟨i, p, rfl⟩ := p; obtain ⟨u, q, h⟩ := q
  cases c.injOn_exp (e.right_subset q) (e.left_subset p) h
  exact congrArg _ (le_antisymm p.2 (e.join ▸ q.1))

include h in
lemma angle_eq_middle_end {x : S.X} (p : x ∈ a.closedSector T R) (q : x ∈ b.closedSector T R) :
    faceAngle T x = a.endR :=
  e.eq_middle_end ((mem_closedSector T h _).mp p).2 ((mem_closedSector T h _).mp q).2

include h
lemma openSector_union :
    openSector T b R ∪ openSector T a R = openSector T c R \ meridian T R a.endR := by
  ext x; simp only [mem_union, mem_openSector T h, ← and_or_left, meridian, Set.mem_sdiff,
    mem_inter_iff, mem_preimage, mem_singleton_iff, and_assoc]
  refine and_congr_right (fun u => ?_)
  simp only [openRegion_subset T R u, true_and]; exact e.openArc_union

lemma sectorGluing : (sector T h b D F).Gluing (sector T h a E D) (sector T h c E F) := by
  have m : b.endL ∈ c.openArc :=
    mem_image_of_mem _ (show b.lo ∈ c.interiorInterval from ⟨e.lower_lt, e.close ▸ b.pos⟩)
  constructor
  · change closedSector T c R = closedSector T b R ∪ closedSector T a R; ext x
    simp only [mem_union, mem_closedSector T h, e.closedArc_union, ← and_or_left]
  · exact image_mono (Set.prod_mono (image_mono e.right_open) Subset.rfl)
  · exact image_mono (Set.prod_mono (image_mono e.left_open) Subset.rfl)
  · intro x p
    exact ⟨p.1, fun q => b.endL_notMem_openArc
        (((e.angle_eq_middle_end h p.2 p.1).trans e.ends_meet) ▸ ((mem_openSector T h _).mp q).2)⟩
  · intro x p
    exact ⟨p.2, fun q => a.endR_notMem_openArc ((e.angle_eq_middle_end h p.2 p.1) ▸
          ((mem_openSector T h _).mp q).2)⟩
  · intro x p
    rw [BoundaryLink.frame_right T h a E D (e.angle_eq_middle_end h p.2 p.1),
        BoundaryLink.frame_left T h b D F ((e.angle_eq_middle_end h p.2 p.1).trans e.ends_meet)]
  · exact fun _ _ => EventuallyEq.rfl
  · intro x
    by_cases i : x ∈ openRegion T R; swap
    · exact ⟨fun _ => (BoundaryLink.boundaryFrame_vanishes _ h _ _ _ i).trans
          (BoundaryLink.boundaryFrame_vanishes _ h _ _ _ i).symm,
        fun _ => (BoundaryLink.boundaryFrame_vanishes _ h _ _ _ i).trans (BoundaryLink.boundaryFrame_vanishes _ h _ _ _ i).symm⟩
    constructor
    · intro p
      have k := (show x ∈ (sector T h b D F).edge from ⟨p.2, fun q => p.1.2 (by
        change x ∈ openSector T c R
        rw [mem_openSector T h]; exact ⟨i, image_mono e.right_open ((mem_openSector T h b).1 q).2⟩ )⟩)
      rcases boundary_subset_meridians h k i with l|l
      · exact (p.1.2 ((mem_openSector T h c).mpr ⟨i, (show faceAngle T x = b.endL from l.2) ▸
                m⟩)).elim
      rw [BoundaryLink.frame_right T h b D F l.2, BoundaryLink.frame_right T h c E F
          ((show faceAngle T x = b.endR from l.2).trans e.right_end_eq)]
    intro p
    have k := (show x ∈ (sector T h a E D).edge from ⟨p.2, fun q => p.1.2 (by
      change x ∈ openSector T c R
      rw [mem_openSector T h]; exact ⟨i, image_mono e.left_open ((mem_openSector T h a).1 q).2⟩ )⟩)
    rcases boundary_subset_meridians h k i with l|l
    · rw [BoundaryLink.frame_left T h a E D l.2, BoundaryLink.frame_left T h c E F
          ((show faceAngle T x = a.endL from l.2).trans e.left_end_eq)]
    exact (p.1.2 ((mem_openSector T h c).mpr ⟨i,
            ((show faceAngle T x = a.endR from l.2).trans e.ends_meet).symm ▸ m⟩)).elim
  exact fun _ => ⟨fun _ => EventuallyEq.rfl, fun _ => EventuallyEq.rfl⟩

omit e in
private lemma boundary_frame {s} {E D : BoundaryLink R} {p : Region.Filling (tubeRegion T R h)}
    (l : ParallelNear h s.endL p E) (q : ParallelNear h s.endR p D) (x) (hx : x ∈
        (sector T h s E D).edge) :
    p.frame =ᶠ[𝓝 x] (sector T h s E D).boundaryFrame x := by
  by_cases i : x ∈ openRegion T R; swap
  · exact (p.collar x ⟨s.closedSector_subset_closedRegion T hx.1, i⟩).trans
      (BoundaryLink.boundaryFrame_vanishes _ h _ _ _ i).symm
  rcases boundary_subset_meridians h hx i with m|m
  · rw [BoundaryLink.frame_left T h s E D m.2]; exact l.germ _ m
  rw [BoundaryLink.frame_right T h s E D m.2]; exact q.germ _ m

lemma splits_at_middle {p : Region.Filling (tubeRegion T R h)} (t : (sector T h c E F).carrier ⊆
      (tubeRegion T R h).carrier)
    (k : Filling.Restrictable (sector T h c E F) p)
    (l : ParallelNear h c.endL p E) (d : ParallelNear h a.endR p D)
      (r : ParallelNear h c.endR p F) :
    (e.sectorGluing h (D := D)).SplitsAlong (p.restrictFilling t k) where
  avoids_cut x w := by
    change x ∈ openSector T b R ∪ openSector T a R; rw [e.openSector_union h]; refine ⟨(p.restrictFilling t k).bodies w, ?_⟩
    obtain ⟨s, v, g⟩ := (mem_bodies _).1 w; exact Set.disjoint_left.mp d.avoids
      ((mem_bodies _).2 ⟨s, (List.mem_filter.mp v).1, g⟩)
  left_boundary := boundary_frame h (e.ends_meet ▸ d) (e.right_end_eq.symm ▸ r)
  right_boundary := boundary_frame h (e.left_end_eq.symm ▸ l) d

end Concatenates

lemma lo_complement_complement (s : Arc) : s.complement.complement.lo = s.lo+2*π := rfl

lemma hi_complement_complement (s : Arc) : s.complement.complement.hi = s.hi+2*π := rfl

lemma endL_complement_complement (s : Arc) : s.complement.complement.endL = s.endL :=
  (s.completes_complement.closes).symm

lemma endR_complement_complement (s : Arc) : s.complement.complement.endR = s.endR :=
  (s.complement.completes_complement.closes).symm

lemma openArc_complement_complement (s : Arc) : s.complement.complement.openArc = s.openArc := by
  unfold openArc; ext x; constructor
  · rintro ⟨y, p, rfl⟩; refine ⟨y-2*π, ?_, ?_⟩
    · obtain ⟨a, b⟩ := (show s.lo+2*π < _ ∧ _ < s.hi+2*π from p)
      refine ⟨by linarith, by linarith⟩
    exact Circle.periodic_exp.sub_eq y
  rintro ⟨y, p, rfl⟩; refine ⟨y+2*π, ⟨?_, ?_⟩, Circle.exp_add_two_pi _⟩
  · rw [s.lo_complement_complement]; exact add_lt_add_left p.1 _
  rw [s.hi_complement_complement]; exact add_lt_add_left p.2 _

lemma mem_closedArc_iff {x} (s : Arc) :
    x ∈ s.closedArc ↔ x = s.endL ∨ x = s.endR ∨ x ∈ s.openArc := by
  by_cases p : x ∈ s.openArc; simp [p, s.openArc_subset_closedArc p]
  simp only [p, or_false]; exact ⟨fun h => s.eq_endpoint h p, fun h => h.elim (fun i => i ▸ s.endL_mem_closedArc) fun i => i ▸ s.endR_mem_closedArc⟩

lemma closedArc_complement_complement (s : Arc) :
    s.complement.complement.closedArc = s.closedArc := by
  ext x; rw [mem_closedArc_iff, mem_closedArc_iff, endL_complement_complement, endR_complement_complement, openArc_complement_complement]

lemma sector_complement_complement (s : Arc) (T : FramedTube S.X) :
    sector T h s.complement.complement E D = sector T h s E D := by
  classical
  unfold sector openSector closedSector; simp only [openArc_complement_complement, closedArc_complement_complement]
  congr 1; funext x; simp only [endL_complement_complement, endR_complement_complement]

end Arc

end

end OAI.Geometry.Skein.Sector.Meridian

/-!
## A standard axis in the disk

Not an embedding of the core pair of X in a ball.
-/

namespace OAI.Geometry.Skein.Sector.Meridian

open scoped ContDiff _root_.Manifold _root_.Topology Function RealInnerProductSpace
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

namespace Transport
open Skein SeparatingCut

/-- A smooth open embedding of the `OpenSolidTorus` into the rim. -/
structure AxisChart where
  embedding : Manifold.SmoothPartialEquiv SolidTorusModel (Euclidean 3) OpenSolidTorus ThreeSphere
  total : embedding.source = univ

namespace AxisChart

private def pole : ThreeSphere := ⟨EuclideanSpace.single 0 1, by simp⟩

def stereographicChart := ofChartAt (Euclidean 3) ThreeSphere (-pole)

lemma stereographicChart_target : stereographicChart.target = univ := by
  have : Fact (Module.finrank ℝ AmbientSpace = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  change (stereographic' 3 (-(-pole))).target = univ; simp

open _root_.OAI.Geometry.Skein.ProductCharts (axes)

def euclideanEquiv : (ℂ × ℝ) ≃L[ℝ] Euclidean 3 :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean])

def radialTube (p : OpenSolidTorus) : ℂ × ℝ := (Real.exp (axes p.2).1 • (p.1 : ℂ), (axes p.2).2)

open Classical in
def argument (z : ℂ) : Circle :=
  if p : z = 0 then 1 else ⟨‖z‖⁻¹ • z, Metric.mem_sphere.mpr (by simp [p])⟩

@[simp] lemma argument_coe (z : ℂ) (p : z ≠ 0) : (argument z : ℂ) = ‖z‖⁻¹ • z := by
  classical simp [argument, p]

private lemma smoothAt_circle {f : ℂ → Circle} {x : ℂ}
    (h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y => (f y : ℂ)) x) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ f x := by
  have := finrank_real_complex_fact'
  rw [contMDiffAt_iff_target]
  let v := -(f x)
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ)
    1 (ne_zero_of_mem_unit_sphere v)).repr
  refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr h.continuousAt, ?_⟩
  have a : (innerSL ℝ (v : ℂ) (f x : ℂ)) ≠ 1 := by simp [v]; norm_num
  have ht :=
    (isClosed_eq (innerSL ℝ (v : ℂ)).continuous (continuous_const (y := (1 : ℝ)))).isOpen_compl
  have hc := (contDiffOn_stereoToFun (n := (⊤ : WithTop ENat)) (v := (v : ℂ))).contDiffAt
    (ht.mem_nhds (show (f x : ℂ)∈ {y | innerSL ℝ (v : ℂ) y = 1}ᶜ from a))
  have hp := U.contDiff.contDiffAt.comp (f x : ℂ) hc
  change ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ ((U ∘ stereoToFun (v : ℂ)) ∘ (fun y => (f y : ℂ))) x
  exact (hp.of_le le_top).contMDiffAt.comp x h

lemma argument_smooth {x : ℂ} (hx : x ≠ 0) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ argument x := by
  apply smoothAt_circle; rw [contMDiffAt_iff_contDiffAt]
  have j : ContDiffAt ℝ ∞ (fun x : ℂ => ‖x‖) x := contDiffAt_norm ℝ hx
  refine ((j.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with z k; exact argument_coe z k

def logCoordinates (p : ℂ × ℝ) := (argument p.1, axes.symm (Real.log ‖p.1‖, p.2))

lemma tube_norm (p : OpenSolidTorus) : ‖(radialTube p).1‖ = Real.exp (axes p.2).1 := by
  simp [radialTube]

def radialCoordinates : Manifold.SmoothPartialEquiv SolidTorusModel (ℂ×ℝ) OpenSolidTorus (ℂ×ℝ) where
  toFun := radialTube
  invFun := logCoordinates
  source := univ
  target := Prod.fst ⁻¹' {0}ᶜ
  open_source := isOpen_univ
  open_target := isOpen_compl_singleton.preimage continuous_fst
  map_source' p _ := (show (radialTube p).1 ≠ 0 from norm_ne_zero_iff.mp (by rw [tube_norm]; exact (Real.exp_pos _).ne'))
  map_target' _ _ := trivial
  left_inv' p _ := by
    have h : (radialTube p).1 ≠ 0 := norm_ne_zero_iff.mp (by rw [tube_norm]; exact (Real.exp_pos _).ne')
    refine Prod.ext (Subtype.ext (show (argument _ : ℂ) = _ from ?_)) ?_
    · rw [argument_coe _ h, tube_norm]; exact inv_smul_smul₀ (Real.exp_ne_zero _) _
    unfold logCoordinates; rw [tube_norm, Real.log_exp]; exact axes.symm_apply_apply _
  right_inv' p h := by
    change p.1 ≠ 0 at h
    unfold radialTube logCoordinates; dsimp only; rw [ContinuousLinearEquiv.apply_symm_apply]; dsimp; rw [argument_coe _ h, Real.exp_log (norm_pos_iff.mpr h)]; simp [h]
  contMDiffOn_toFun := by
    have := finrank_real_complex_fact'
    let f : Euclidean 2 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp axes.toContinuousLinearMap; let g : Euclidean 2 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp axes.toContinuousLinearMap
    rw [modelWithCornersSelf_prod]; refine (contMDiffOn_prod_module_iff _).mpr ⟨?_, ?_⟩
    exact (((Real.contDiff_exp.contMDiff.comp (f.contMDiff.comp contMDiff_snd)).smul
          (contMDiff_coe_sphere.comp contMDiff_fst)).contMDiffOn)
    exact (g.contMDiff.comp contMDiff_snd).contMDiffOn
  contMDiffOn_invFun p hp := by
    rw [modelWithCornersSelf_prod (E := Euclidean 1) (F := Euclidean 2)]; apply ContMDiffAt.contMDiffWithinAt
    apply ContMDiffAt.prodMk
    · exact (argument_smooth (x := p.1) hp).comp p contDiff_fst.contMDiff.contMDiffAt
    exact (axes.symm.contDiff.contMDiff.contMDiffAt).comp p
      (((((contDiffAt_norm ℝ (show p.1 ≠ 0 from hp)).comp p contDiffAt_fst).log
            (norm_ne_zero_iff.mpr (show p.1 ≠ 0 from hp))).prodMk contDiffAt_snd).contMDiffAt)

def standard : AxisChart where
  embedding := (radialCoordinates.trans (ofLinearEquiv euclideanEquiv)).trans stereographicChart.symm
  total := Set.eq_univ_of_forall fun x => ⟨⟨trivial, trivial⟩,
    (show euclideanEquiv (radialTube x) ∈ stereographicChart.target from stereographicChart_target.symm ▸ (mem_univ _))⟩

abbrev OrthogonalMap := AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace

private def sphereMap (A : OrthogonalMap) (x : ThreeSphere) : ThreeSphere :=
  ⟨A (x : AmbientSpace), by simp⟩

lemma sphereSmooth (A : OrthogonalMap) : ContMDiff (𝓡 3) (𝓡 3) ∞ (sphereMap A) := by
  intro x; exact RadialCoordinates.contMDiffAt_of_coe ((A.contDiff.contMDiff).contMDiffAt.comp _
    (f := ((↑) : ThreeSphere → AmbientSpace)) RadialCoordinates.coe_smooth.contMDiffAt)

def sphereIso (A : OrthogonalMap) : ThreeSphere ≃ₘ⟮𝓡 3, 𝓡 3⟯ ThreeSphere where
  toFun := sphereMap A
  invFun := sphereMap A.symm
  left_inv x := Subtype.ext (A.symm_apply_apply x.val)
  right_inv x := Subtype.ext (A.apply_symm_apply x.val)
  contMDiff_toFun := sphereSmooth A
  contMDiff_invFun := sphereSmooth _

def tilt (s : AxisChart) (A : OrthogonalMap) : AxisChart :=
  ⟨s.embedding.trans (sphereIso A).toPartialDiffeomorph, by simp [s.total]⟩

lemma tilt_apply (s : AxisChart) (A : OrthogonalMap) (x : OpenSolidTorus) :
    (((s.tilt A).embedding x) : AmbientSpace) = A (s.embedding x) := rfl

end AxisChart
end Transport

end

end OAI.Geometry.Skein.Sector.Meridian

/-! Resolve a sector's coordinates in the disk. -/

namespace OAI.Geometry.Skein.Sector.Meridian.Transport

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut Region
open scoped Arc
variable {S : Ambient} (T : FramedTube S.X)
open _root_.OAI.Geometry.Skein.ProductCharts (prod)

def chartDomain (t : ℝ) := Arc.angleDomain t ×ˢ openTube 1

def angularChart (t : ℝ) :=
  (prod (Arc.chart t) (refl SolidTorusModel OpenSolidTorus)).trans (Arc.standard T)

lemma subset_chart_source (t : ℝ) : chartDomain t ⊆ (angularChart T t).source := fun _x p =>
  ⟨⟨p.1, trivial⟩, (Arc.standard_source T).2 (T.source_contains ⟨trivial, p.2⟩)⟩

def restrictedChart (t : ℝ) :=
  (angularChart T t).restrSource (chartDomain t) (isOpen_Ioo.prod (isOpen_openTube _))

@[simp] lemma restrictedChart_source (t : ℝ) : (restrictedChart T t).source = chartDomain t :=
  inter_eq_right.mpr (subset_chart_source T t)

@[simp] lemma restrictedChart_fun (t : ℝ) (x : ℝ × OpenSolidTorus) :
    restrictedChart T t x = Arc.standard T (Circle.exp x.1, x.2) := rfl

lemma restrictedChart_coverage (t : ℝ) : ∀ x ∈ chartDomain t, x ∈ (restrictedChart T t).source :=
  restrictedChart_source _ t|>.ge

lemma restrictedChart_connected (t : ℝ) : IsPreconnected (restrictedChart T t).target := by
  have i : IsPreconnected (chartDomain t) := by
    have a : openTube 1 = (univ : Set Circle) ×ˢ Metric.ball (0 : Euclidean 2) 1 :=
      Set.ext fun x => (and_iff_right trivial).symm
    rw [chartDomain, a]; exact isPreconnected_Ioo.prod (isPreconnected_univ.prod ((convex_ball ..).isPreconnected))
  let q := restrictedChart T t
  have p : q '' chartDomain t = q.target := by rw [← restrictedChart_source T]; exact q.toPartialEquiv.image_source_eq_target
  rw [← p]; exact i.image q (q.continuousOn.mono (restrictedChart_source _ _).ge)

namespace AxisChart
variable (P : AxisChart)
/-- Real time maps to outgoing sphere radius. -/
def polarChart :
    Manifold.SmoothPartialEquiv (ℝ × SolidTorusModel) AmbientSpace (ℝ × OpenSolidTorus)
      AmbientSpace :=
  (prod (refl ℝ ℝ) P.embedding).trans RadialCoordinates.radial

@[simp] lemma polarChart_source : P.polarChart.source = univ := by
  apply eq_univ_of_forall
  intro x
  exact ⟨⟨trivial, P.total.symm ▸ mem_univ x.2⟩, trivial⟩

@[simp] lemma polarChart_apply (x : ℝ × OpenSolidTorus) :
    P.polarChart x = RadialCoordinates.radial (x.1, P.embedding x.2) := rfl

def sectorToBall (t : ℝ) : Manifold.SmoothChart AmbientSpace S.X :=
  (restrictedChart T t).symm.trans P.polarChart

@[simp] lemma sectorToBall_source (t : ℝ) :
    (P.sectorToBall T t).source = (restrictedChart T t).target := by
  simp [sectorToBall]

lemma sectorToBall_apply {t : ℝ} {x : ℝ × OpenSolidTorus} (u : x ∈ chartDomain t) :
    P.sectorToBall T t (restrictedChart T t x) = P.polarChart x := by
  change P.polarChart ((restrictedChart T t).symm ((restrictedChart T t) x)) = _; rw [(restrictedChart T t).symm_apply_apply (restrictedChart_coverage T t x u)]

lemma charts_agree_locally {t s : ℝ} {x : ℝ × OpenSolidTorus} (u : x ∈ chartDomain t)
    (v : x ∈ chartDomain s) :
    (P.sectorToBall T t : S.X → AmbientSpace) =ᶠ[𝓝 (restrictedChart T t x)] P.sectorToBall T s := by
  apply ((restrictedChart T t).eventually_iff_comp (restrictedChart_coverage T t x u)).mpr
  filter_upwards [(show IsOpen (chartDomain t) from isOpen_Ioo.prod (isOpen_openTube 1)).mem_nhds u,
    (show IsOpen (chartDomain s) from isOpen_Ioo.prod (isOpen_openTube 1)).mem_nhds v] with z k j
  exact (P.sectorToBall_apply T k).trans (P.sectorToBall_apply T j).symm

def PreservesOrientation (T : FramedTube S.X) (P : AxisChart) :=
  ∀ t : ℝ, S.orientation.PreservesOrientation (Manifold.ChartOrientation.standard AmbientSpace)
    (P.sectorToBall T t)

private def basePoint : OpenSolidTorus := (1, 0)

include P T in
private lemma positive_here (t s : ℝ) (u : s ∈ Arc.angleDomain t) :
    (S.orientation.PreservesOrientation (Manifold.ChartOrientation.standard AmbientSpace)
        (P.sectorToBall T t)) ↔ S.orientation.positive (P.sectorToBall T t)
      (restrictedChart T t (s, basePoint)) := by
  rw [S.orientation.chart_preservesOrientation_iff]
  have i : basePoint ∈ openTube 1 := Metric.mem_ball_self zero_lt_one
  have j := (restrictedChart T t).mem_target (restrictedChart_coverage T t (s, basePoint) ⟨u, i⟩)
  exact ⟨fun p => p _ ((P.sectorToBall_source T _).symm ▸ j), fun p x hx =>
    (S.orientation.positive_iff_of_isPreconnected (restrictedChart_connected T t) _ (P.sectorToBall_source T t).ge j ((P.sectorToBall_source T t) ▸ hx)).1 p⟩

private lemma locally_constant_orientation (t : ℝ) :
    ∀ᶠ y in 𝓝 t, S.orientation.PreservesOrientation (Manifold.ChartOrientation.standard
        AmbientSpace) (P.sectorToBall T t) ↔ S.orientation.PreservesOrientation
      (Manifold.ChartOrientation.standard AmbientSpace) (P.sectorToBall T y) := by
  have e (x : ℝ) : x ∈ Arc.angleDomain x := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  filter_upwards [isOpen_Ioo.mem_nhds (e t)] with y v
  rw [P.positive_here T t y v, P.positive_here T y y (e y)]
  have i : basePoint ∈ openTube 1 := Metric.mem_ball_self zero_lt_one
  have j : (y, basePoint) ∈ chartDomain t := ⟨v, i⟩
  have k : (y, basePoint) ∈ chartDomain y := ⟨e y, i⟩
  exact S.orientation.positive_congr ((P.sectorToBall_source T t).symm ▸
      (restrictedChart T t).mem_target (restrictedChart_coverage T t _ j))
      ((P.sectorToBall_source T y).symm ▸ (restrictedChart T y).mem_target (restrictedChart_coverage T y _ k)) (P.charts_agree_locally T j k)

lemma conforms_of (u : S.orientation.PreservesOrientation
      (Manifold.ChartOrientation.standard AmbientSpace) (P.sectorToBall T 0)) :
    PreservesOrientation T P := by
  have g :
      IsLocallyConstant (fun t => S.orientation.PreservesOrientation
          (Manifold.ChartOrientation.standard AmbientSpace) (P.sectorToBall T t)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun t => ((P.locally_constant_orientation T t).mono fun y m => propext m.symm)
  exact fun y => g.apply_eq_of_preconnectedSpace 0 y ▸ u

lemma tilted (t : ℝ) (A : OrthogonalMap) :
    ((P.tilt A).sectorToBall T t : S.X→AmbientSpace) = (P.sectorToBall T t).trans
      (ofLinearEquiv A.toContinuousLinearEquiv) := by
  funext x; let p := (restrictedChart T t).symm x
  change Real.exp p.1 • (((P.tilt A).embedding p.2) : AmbientSpace) =
    A (Real.exp p.1 • (P.embedding p.2 : AmbientSpace))
  rw [tilt_apply]; exact (map_smul A _ _).symm

lemma reflection :
    ∃ A : OrthogonalMap, A.toContinuousLinearEquiv.toContinuousLinearMap.det < 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : AmbientSpace)
  let K := (ℝ ∙ v)ᗮ
  refine ⟨K.reflection, ?_⟩
  change LinearMap.det K.reflection.toLinearMap < 0
  rw [K.det_reflection, show Module.finrank ℝ _ = 1 from ?_]; norm_num
  dsimp [K]; rw [Submodule.orthogonal_orthogonal]; exact finrank_span_singleton hv

theorem always : ∃ A : OrthogonalMap, PreservesOrientation T (AxisChart.standard.tilt A) := by
  let P := AxisChart.standard.tilt (.refl ℝ AmbientSpace)
  by_cases p : S.orientation.PreservesOrientation (Manifold.ChartOrientation.standard AmbientSpace) (P.sectorToBall T 0)
  · exact ⟨_, P.conforms_of T p⟩
  obtain ⟨A, d⟩ := reflection
  refine ⟨A, (AxisChart.standard.tilt A).conforms_of T ?_⟩
  let x : S.X := restrictedChart T 0 (0, basePoint)
  have v : (0 : ℝ) ∈ Arc.angleDomain 0 := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have j : ((0 : ℝ), basePoint) ∈ chartDomain 0 :=
    ⟨v, (show basePoint ∈ openTube 1 from Metric.mem_ball_self zero_lt_one)⟩
  have U (P : AxisChart) : x ∈ (P.sectorToBall T 0).source :=
    (P.sectorToBall_source T 0).symm ▸ (restrictedChart T 0).mem_target
      (restrictedChart_coverage T _ _ j)
  have e : ¬ S.orientation.positive (P.sectorToBall T 0) x := mt (P.positive_here T 0 0 v).mpr p
  apply ((AxisChart.standard.tilt A).positive_here T _ _ v).mpr
  refine (S.orientation.positive_congr (x := x) (b := (AxisChart.standard.tilt A).sectorToBall T 0)
      (a := (P.sectorToBall T 0).trans (ofLinearEquiv A.toContinuousLinearEquiv))
    ⟨U P, trivial⟩ (U _) ?_).mp ((S.orientation.positive_trans_negative_det_iff _ x (U _) _ d).mpr e)
  exact Eventually.of_forall fun z => Eq.symm (congrFun (tilted T AxisChart.standard 0 A) z)

def positiveAxis (T : FramedTube S.X) : OrthogonalMap := (always T).choose

lemma preservesOrientation_positiveAxis :
    PreservesOrientation T (AxisChart.standard.tilt (positiveAxis T)) :=
  (always T).choose_spec

end AxisChart

end

end OAI.Geometry.Skein.Sector.Meridian.Transport
