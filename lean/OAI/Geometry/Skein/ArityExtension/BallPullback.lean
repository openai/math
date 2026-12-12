import OAI.Geometry.Skein.ArityExtension.SubballCut
import OAI.Geometry.Skein.EnclosingCut

/-!
Pulling a filling back to the standard ball preserves the boundary collar, slot labels and total
degree.
-/

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

abbrev InsideDisk (b : EmbeddedBall ℬ) := b.body ⊆ disk 4

open Classical in
def pushBall (f : AmbientBall S) (b : EmbeddedBall ℬ) : AmbientBall S :=
  if h : InsideDisk b then b.place f.chart f.preserves_orientation
    (((h.trans Metric.ball_subset_closedBall).trans f.disk_subset_source)) else f

def pushSlot (f : AmbientBall S) (t : DiskReading.Slot S.ballData) : SeparatingCut.Slot S :=
  ⟨pushBall f t.port, t.link, t.deg, t.label⟩

variable {f : AmbientBall S} {b : EmbeddedBall ℬ}

lemma pushBall_eq (h : InsideDisk b) :
    pushBall f b = b.place f.chart f.preserves_orientation
      (((h.trans Metric.ball_subset_closedBall).trans f.disk_subset_source)) :=
  dite_eq_left h

structure CorrespondingSlot (f : AmbientBall S) (u : DiskReading.Slot S.ballData)
    (x : SeparatingCut.Slot S) :
    Prop where
  insideDisk : InsideDisk u.port
  label_eq : x = ⟨x.port, u.link, u.deg, u.label⟩
  chart_germ : ∀ a ∈ closedDisk 4, (f.chart ∘ u.port.chart)=ᶠ[𝓝 a] x.port.chart

namespace CorrespondingSlot
variable {u : DiskReading.Slot S.ballData} {x : SeparatingCut.Slot S} (p : CorrespondingSlot f u x)

lemma pushSlot (h : InsideDisk u.port) :
    CorrespondingSlot f u (ArityExtension.pushSlot f u) :=
  ⟨h, rfl, by unfold ArityExtension.pushSlot; rw [pushBall_eq h];intro;intros;exact EventuallyEq.rfl⟩

open BallIsotopy.EnclosingCut

set_option backward.isDefEq.respectTransparency false in
lemma pullSlot (t : x.port.body ⊆ f.inside) :
    CorrespondingSlot f (BallIsotopy.EnclosingCut.pullSlot f x) x :=
  ⟨by
    unfold BallIsotopy.EnclosingCut.pullSlot; rw [pullBall_eq t]; simp only [InsideDisk, EmbeddedBall.place_body]
    rintro _ ⟨a, i, rfl⟩
    obtain ⟨b, h, rfl⟩ := t i
    rwa [f.chart.symm_apply_apply (f.disk_subset_source (Metric.ball_subset_closedBall h))],
    rfl, by
      intro a i
      let g := (BallIsotopy.EnclosingCut.pullSlot f x).port
      have u := g.chart.open_source.mem_nhds (g.disk_subset_source i)
      unfold g BallIsotopy.EnclosingCut.pullSlot at u
      unfold BallIsotopy.EnclosingCut.pullSlot
      rw [pullBall_eq t] at u ⊢
      filter_upwards [u] with w k
      exact f.chart.apply_symm_apply k.2⟩

include p
lemma image_body : f.chart '' u.port.body = x.port.body :=
  by rw [EmbeddedBall.body,image_image,EmbeddedBall.body]; exact EqOn.image_eq fun a i=> (p.chart_germ a i).self_of_nhds

lemma image_inside : f.chart '' u.port.inside = x.port.inside :=
  by rw [EmbeddedBall.inside,image_image,EmbeddedBall.inside]
     exact EqOn.image_eq fun a i => (p.chart_germ a (Metric.ball_subset_closedBall i)).self_of_nhds

lemma mem_inside_iff {a} (h : a ∈ closedDisk 4) :
    a ∈ u.port.inside ↔ f.chart a ∈ x.port.inside := by
  rw [←p.image_inside]; constructor
  · exact mem_image_of_mem _
  rintro ⟨b, i, w⟩; exact f.chart.injOn_source
    (f.disk_subset_source (Metric.ball_subset_closedBall (p.insideDisk (u.port.inside_sub i)))) (f.disk_subset_source h) w ▸ i

end CorrespondingSlot

lemma mem_holes_iff {m : List (DiskReading.Slot S.ballData)} {l : List (SeparatingCut.Slot S)}
    (p : List.Forall₂ (CorrespondingSlot f) m l)
    {a} (h : a ∈ closedDisk 4) :
    a ∈ slotInteriors m ↔ f.chart a ∈ holes l := by
  induction p with
  | nil => simp [slotInteriors]
  | @cons u x m l i p ih =>
    rw [holes_cons, ←List.singleton_append, slotInteriors_append, slotInteriors_one, mem_union,
        mem_union]
    exact or_congr (i.mem_inside_iff h) ih

variable {L : FramedLink}

structure CorrespondingFilling (F : BallFilling f L) (p : DiskReading.Filling S.ballData L) :
    Prop where
  slots_match : List.Forall₂ (CorrespondingSlot f) p.holes F.slots
  pullback_frame x : x ∈ closedDisk 4 →
    p.sheet.frame x = (F.frame (f.chart x)).comp (f.chart.tangent x)

namespace CorrespondingFilling
variable {F G : BallFilling f L} {p q : DiskReading.Filling S.ballData L}
  (h : CorrespondingFilling F p) (g : CorrespondingFilling G q)
include h
lemma mem_support_iff {x} (i : x ∈ closedDisk 4) :
    x ∈ p.sheet.support ↔ f.chart x ∈ F.sheet.support := by
  rw [← FramedSubmanifold.frame_ne, h.pullback_frame x i, ← FramedSubmanifold.frame_ne]
  exact not_congr
   ⟨fun e => DFunLike.ext _ _ fun a => by
      obtain ⟨b, rfl⟩ := (f.chart.tangentIso (f.disk_subset_source i)).surjective a
      exact DFunLike.congr_fun e b,
    fun e=>by rw [Filling.frame,e];rfl⟩

lemma mem_holes_iff {x} (i : x ∈ closedDisk 4) :
    x ∈ slotInteriors p.holes ↔ f.chart x ∈ holes F.slots :=
  ArityExtension.mem_holes_iff h.slots_match i

lemma frame_germ {x} (i : x ∈ closedDisk 4) :
    F.frame=ᶠ[𝓝 (f.chart x)] (p.sheet.pushforward f.chart).frame := by
  have w := f.disk_subset_source i
  apply (f.chart.eventually_iff_comp w).mpr
  by_cases q : x ∈ disk 4
  · filter_upwards [Metric.isOpen_ball.mem_nhds q] with y a
    ext b : 1
    obtain ⟨b, rfl⟩ :=
      (f.chart.tangentIso (f.disk_subset_source (Metric.ball_subset_closedBall a))).surjective b
    erw [p.sheet.pushforward_frame_apply _ (f.disk_subset_source (Metric.ball_subset_closedBall a))]
    exact DFunLike.congr_fun (h.pullback_frame y (Metric.ball_subset_closedBall a)).symm b
  have k : f.chart x ∈ (ballPiece f L).edge := by
    rw [boundary_ballPiece]
    exact ⟨x, (show x ∈ disk 4 ∪
          unitSphere
          4 by simpa only [disk, closedDisk, unitSphere, Metric.ball_union_sphere] using i).resolve_left
        q, rfl⟩
  filter_upwards [f.chart.open_source.mem_nhds w, (f.chart.continuousAt w).eventually
      (F.collar _ k), p.valid.outerCollar x q] with y j m n
  rw [show F.frame _ = (L.cone.pushforward f.chart).frame _ from m]
  ext b : 1
  obtain ⟨b, rfl⟩ := (f.chart.tangentIso j).surjective b
  erw [p.sheet.pushforward_frame_apply _ j, L.cone.pushforward_frame_apply _ j]
  exact DFunLike.congr_fun (Eq.symm n) _

end CorrespondingFilling

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

variable (f : AmbientBall S) {L : FramedLink} (p : DiskReading.Filling S.ballData L)

lemma forall₂_pushSlot :
    List.Forall₂ (CorrespondingSlot f) p.holes (p.holes.map (pushSlot f)) :=
  List.forall₂_map_right_iff.mpr <|
  List.forall₂_iff_get.mpr ⟨rfl, fun _ i _ => CorrespondingSlot.pushSlot
      (p.valid.fits _ (List.getElem_mem i))⟩

lemma apart_pushSlot (r t : DiskReading.Slot S.ballData) (R : InsideDisk r.port)
    (T : InsideDisk t.port) (x : r.Apart t) :
    (pushSlot f r).Apart (pushSlot f t) := by
  rw [SeparatingCut.Slot.Apart, ←(CorrespondingSlot.pushSlot R).image_body,
      ←(CorrespondingSlot.pushSlot T).image_body]
  rw [Set.disjoint_left]; rintro _ ⟨a, i, rfl⟩ ⟨b, j, w⟩
  cases f.chart.injOn_source (f.disk_subset_source (Metric.ball_subset_closedBall (T j))) (f.disk_subset_source (Metric.ball_subset_closedBall (R i))) w
  exact Set.disjoint_left.mp x i j

def pushFilling : BallFilling f L where
  slots := p.holes.map (pushSlot f)
  sheet := p.sheet.pushforward f.chart
  apart := List.pairwise_map.mpr (p.valid.apart.imp_of_mem
    (fun {r t} i j a => apart_pushSlot f r t (p.valid.fits r i) (p.valid.fits t j) a))
  bodies := by
    intro x i; obtain ⟨t, i, m⟩ := (mem_bodies _).mp i
    obtain ⟨r, j, rfl⟩ := List.mem_map.mp i
    have h := p.valid.fits r j
    rw [←(CorrespondingSlot.pushSlot h).image_body] at m
    exact Set.image_mono h m

  matchSlots s m := by
    obtain ⟨r, i, rfl⟩ := List.mem_map.mp m
    unfold pushSlot;rw [pushBall_eq (p.valid.fits r i)]
    have k := p.valid.matching _ i
    constructor
    · exact mt (p.sheet.mem_pushforward_apply _ (f.disk_subset_source (Metric.ball_subset_closedBall
        (p.valid.fits r i (r.port.center_body ℬ))))).mp k.omitted
    intro z i w
    have h := k.collar z i w
    let g : AmbientBall S := r.port.place f.chart f.preserves_orientation
      ((p.valid.fits _ (‹r ∈ p.holes›)).trans (Metric.ball_subset_closedBall.trans f.disk_subset_source))
    filter_upwards [h, g.chart.open_source.mem_nhds (g.disk_subset_source i)] with a j t
    exact (PuncturedSurface.ball_comp f.chart r.port.chart p.sheet t).trans j
  bound := by
    change IsCompact ((p.sheet.pushforward f.chart).support ∩ (f.body \ _))
    convert p.valid.compact.image_of_continuousOn (f := f.chart)
      (f.chart.continuousOn.mono (inter_subset_right.trans f.disk_subset_source)) using 1
    ext x; constructor
    · rintro ⟨i, ⟨a, w, rfl⟩, k⟩
      exact ⟨_, ⟨⟨(p.sheet.mem_pushforward_apply _ (f.disk_subset_source w)).mp i,
        mt (mem_holes_iff (forall₂_pushSlot f p) w).mp k⟩, w⟩, rfl⟩
    rintro ⟨a, ⟨⟨i, k⟩, w⟩, rfl⟩
    exact ⟨(p.sheet.mem_pushforward_apply _ (f.disk_subset_source w)).mpr i, ⟨_, w, rfl⟩,
      mt (mem_holes_iff (forall₂_pushSlot f p) w).mpr k⟩

  collar x i := by
    rw [boundary_ballPiece] at i
    obtain ⟨a, k, rfl⟩ := i
    have g := f.disk_subset_source (Metric.sphere_subset_closedBall k)
    have t:a∉disk 4:=by simp [disk,Metric.mem_ball,show dist _ _=1 from k]
    apply (f.chart.eventually_iff_comp g).mpr
    filter_upwards [p.valid.outerCollar a t, f.chart.open_source.mem_nhds g] with x v g
    ext y : 1
    obtain ⟨y, rfl⟩ := (f.chart.tangentIso g).surjective y
    change (p.sheet.pushforward f.chart).frame (f.chart x) (f.chart.tangent x y) =
      (L.cone.pushforward f.chart).frame (f.chart x) (f.chart.tangent x y)
    rw [p.sheet.pushforward_frame_apply _ g, L.cone.pushforward_frame_apply _ g]
    exact DFunLike.congr_fun v y

lemma corresponds_pushFilling : CorrespondingFilling (pushFilling f p) p :=
  ⟨forall₂_pushSlot f p, fun _ i => (DFunLike.ext _ _ (p.sheet.pushforward_frame_apply _
          (f.disk_subset_source i)) :
    _ = _).symm⟩

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

namespace BallPullback
variable {f : AmbientBall S} {L : FramedLink} (t : BallFilling f L)

-- Surrounding port coordinate from X.
variable {s : SeparatingCut.Slot S}

private lemma slot_subset_target (p : s ∈ t.slots) : s.port.body ⊆ f.chart.target :=
  ((ball_subset_interior (t.bodies) p).trans f.inside_sub).trans f.body_sub_target

def pullSlot (s : SeparatingCut.Slot S) (p : s ∈ t.slots) : DiskReading.Slot S.ballData :=
  ⟨s.port.place f.chart.symm ((Manifold.ChartOrientation.standard
          AmbientSpace).preservesOrientation_symm f.preserves_orientation) (slot_subset_target t p),
      s.link, s.deg, s.label⟩

set_option backward.isDefEq.respectTransparency false in
lemma body_subset_disk (p : s ∈ t.slots) : (pullSlot t s p).port.body ⊆ disk 4 := by
  simp only [pullSlot, EmbeddedBall.place_body]
  rintro _ ⟨x, y, rfl⟩
  obtain ⟨z, h, rfl⟩ := ball_subset_interior (t.bodies) p y
  change f.chart.symm (f.chart z) ∈ _; rwa [f.chart.symm_apply_apply (f.disk_subset_source (Metric.ball_subset_closedBall h))]

set_option backward.isDefEq.respectTransparency false in
private lemma mem_inside_iff (p : s ∈ t.slots) {x} (i : x ∈ closedDisk 4) :
    x ∈ (pullSlot t s p).port.inside ↔ f.chart x ∈ s.port.inside := by
  simp only [pullSlot, EmbeddedBall.place_inside]; constructor
  · rintro ⟨y, u, g⟩
    erw [←g, show (f.chart _) = _ from f.chart.apply_symm_apply (slot_subset_target t p (s.port.inside_sub u))]; exact u
  exact fun k => ⟨_, k, f.chart.symm_apply_apply (f.disk_subset_source i)⟩

local notation "🏙" => t.sheet.pushforward f.chart.symm
lemma collar_germ : ∀ x ∈ closedDisk 4 \ disk 4, (🏙).frame=ᶠ[𝓝 x] L.cone.frame := by
  intro x p
  have i : x ∈ unitSphere 4 :=
    (show x ∈ disk 4 ∪ unitSphere
        4 by simpa only [disk, closedDisk, unitSphere, Metric.ball_union_sphere] using p.1).resolve_left
      p.2
  have h := f.disk_subset_source p.1
  filter_upwards [f.chart.open_source.mem_nhds h, (f.chart.continuousAt h).eventually
      (t.collar _ ((boundary_ballPiece f L).symm ▸ ⟨x, i, rfl⟩))] with w k u
  ext y : 1
  rw [t.sheet.pushforward_frame f.chart.symm (show w ∈ _ from k), ContinuousLinearMap.comp_apply]; change t.frame (f.chart w) _ = _;
  rw [show t.frame _ = _ from u]; exact L.cone.pushforward_frame_apply _ k _

def sheet : FramedSubmanifold AmbientSpace AmbientSpace 2 :=
  SheetGluing.sheet Metric.isOpen_ball Metric.isClosed_closedBall Metric.ball_subset_closedBall
    (collar_germ t)

lemma matches_sheet (s : SeparatingCut.Slot S) (p : s ∈ t.slots) :
    (pullSlot t s p).Matches (sheet t) := by
  have h := t.matchSlots s p
  have k : (pullSlot t s p).Matches (🏙) := by
    constructor
    · exact mt ((t.sheet.mem_pushforward_apply f.chart.symm (slot_subset_target t p
              (s.port.center_body _))).mp) h.omitted
    intro z zh zn
    filter_upwards [(pullSlot t s p).port.chart.open_source.mem_nhds
        ((pullSlot t s p).port.disk_subset_source zh), h.collar z zh zn] with y u c

    exact (PuncturedSurface.ball_comp f.chart.symm s.port.chart t.sheet u).trans c
  exact k.congr (pullSlot t s p)
    (fun _ p' => (SheetGluing.inside (C := disk 4) (D := closedDisk 4) Metric.isOpen_ball Metric.isClosed_closedBall _
      (collar_germ t) (Metric.ball_subset_closedBall (body_subset_disk t p p'))).symm)

abbrev slotAt (i : Fin t.slots.length) := pullSlot t (t.slots.get i) (List.get_mem ..)

set_option backward.isDefEq.respectTransparency false in
private lemma apart_slotAt {i j} (p : i < j) :
    DiskReading.Slot.Apart (slotAt t i) (slotAt t j) := by
  have k : t.slots.Pairwise SeparatingCut.Slot.Apart := t.apart
  rw [← List.ofFn_get t.slots] at k

  simp only [slotAt, pullSlot, DiskReading.Slot.Apart, EmbeddedBall.place_body]
  rw [Set.disjoint_left]; rintro _ ⟨x, l, rfl⟩ ⟨y, m, h⟩
  exact Set.disjoint_left.mp (List.pairwise_ofFn.mp k p) l (f.chart.symm.injOn_source
      (slot_subset_target t (List.get_mem t.slots j) m) (slot_subset_target t
        (List.get_mem t.slots i) l) h ▸ m)

private lemma mem_support_iff {x} (i : x ∈ closedDisk 4) :
    x ∈ (sheet t).support ↔ f.chart x ∈ t.sheet.support := by
  unfold sheet; rw [← FramedSubmanifold.frame_ne, (SheetGluing.inside _ _ _ _ i).self_of_nhds, FramedSubmanifold.frame_ne]; exact FramedSubmanifold.mem_pushforward _ _ (f.disk_subset_source i)

lemma mem_holes_iff {x} (i : x ∈ closedDisk 4) :
    x ∈ slotInteriors (List.ofFn (slotAt t)) ↔ f.chart x ∈ holes t.slots := by
  rw [slotInteriors_ofFn]
  simp only [slotAt, mem_inside_iff t _ i, mem_iUnion]
  rw [mem_holes]; refine ⟨fun ⟨j, v⟩ => ⟨_, List.get_mem t.slots j, v⟩, ?_⟩
  rintro ⟨s, u, v⟩; obtain ⟨j, rfl⟩ := List.mem_iff_get.mp u; exact ⟨j, v⟩

private lemma isCompact_surface :
    IsCompact (((sheet t).support∩(slotInteriors (List.ofFn (slotAt t)))ᶜ)∩ closedDisk 4) := by
  rw [show (((sheet t).support∩(slotInteriors (List.ofFn (slotAt t)))ᶜ)∩ closedDisk 4) =
      f.chart.symm '' ((t.sheet.support ∩ t.puncturedRegion)∩ f.body) from ?_]
  · exact (t.bound.inter_right f.body_closed).image_of_continuousOn (f.chart.symm.continuousOn.mono
        (inter_subset_right.trans f.body_sub_target))
  ext x; constructor
  · rintro ⟨⟨k, h⟩, m⟩; have s := @Set.mem_image_of_mem _ _ f.chart _ _ m
    exact ⟨_, ⟨⟨(mem_support_iff t m).mp k, s, mt (BallPullback.mem_holes_iff t m).mpr h⟩, s⟩,
        f.chart.symm_apply_apply (f.disk_subset_source m)⟩
  rintro ⟨x, ⟨⟨h, m⟩, ⟨y, u, rfl⟩⟩, rfl⟩; rw [f.chart.symm_apply_apply (f.disk_subset_source u)]; exact ⟨⟨(mem_support_iff t u).mpr h, mt (BallPullback.mem_holes_iff t u).mp m.2⟩, u⟩

def operation : DiskReading.IndexedFilling S.ballData L :=
  IndexedFilling.ofList (slotAt t) (sheet t) {
  apart := List.pairwise_ofFn.mpr (fun i j h => apart_slotAt t h)
  fits _ p := by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp p; exact body_subset_disk t ..
  matching _ p := by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp p; exact matches_sheet t ..
  outerCollar x i := SheetGluing.outside _ _ _ (collar_germ t) i
  compact := isCompact_surface t }

def filling := (operation t).list

open BallIsotopy.EnclosingCut

lemma holes_filling :
    (BallPullback.filling t).holes = t.slots.map (BallIsotopy.EnclosingCut.pullSlot f) := by
  change List.ofFn (slotAt t) = _
  conv => rhs; rw [← List.ofFn_get t.slots, List.map_ofFn]
  congr 1
  funext i; rw [Function.comp_apply, BallIsotopy.EnclosingCut.pullSlot, pullBall_eq (ball_subset_interior t.bodies (List.get_mem ..))]; rfl

lemma corresponds_filling :
    CorrespondingFilling t (BallPullback.filling t) where
  slots_match := by
    rw [holes_filling, List.forall₂_map_left_iff]
    exact (List.forall₂_iff_get).mpr ⟨rfl, fun i a _ => CorrespondingSlot.pullSlot
      (ball_subset_interior t.bodies (List.getElem_mem a))⟩
  pullback_frame x i :=
    (SheetGluing.inside Metric.isOpen_ball Metric.isClosed_closedBall Metric.ball_subset_closedBall (collar_germ t) i).self_of_nhds.trans (t.sheet.pushforward_frame f.chart.symm (f.disk_subset_source i))

end BallPullback

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

open BallPullback BallIsotopy.EnclosingCut
variable {f a : AmbientBall S} {L A : FramedLink}
    {F : BallFilling f L} {r l : List (SeparatingCut.Slot S)}
namespace SubballCut
variable (v : SubballCut F r l a A)

def collapsedFilling :=
  BallPullback.filling (v.collapse (BallPullback.filling v.inner).degree
      (BallPullback.filling v.inner).label)

def innerOperation := operation v.inner

lemma read_inner : (BallPullback.filling v.inner).toIndexed = innerOperation v :=
  Filling.list_toIndexed _

include v in
lemma children_innerOperation :
    List.Forall₂ Slot.Same ((innerOperation v).children (pullBall f a))
      (r.map (BallIsotopy.EnclosingCut.pullSlot f)) := by
  conv => right; rw [←List.ofFn_get r, List.map_ofFn]

  refine (show ∀ {n : ℕ} (g k : Fin n→ DiskReading.Slot S.ballData), (∀ i, Slot.Same (g i) (k i)) →
      List.Forall₂ Slot.Same (List.ofFn g) (List.ofFn k) from fun {n} g k h =>
        List.forall₂_iff_get.mpr ⟨by simp, fun i m _=>by simpa using h ⟨i,by simpa using m⟩⟩)
    _ (BallIsotopy.EnclosingCut.pullSlot f ∘r.get) ?_
  intro i; refine ⟨rfl, ?_⟩
  rw [Function.comp_apply, BallIsotopy.EnclosingCut.pullSlot, pullBall_eq v.ball_subset, pullBall_eq
    ((ball_subset_interior v.inside_subset (List.get_mem r i)).trans (a.inside_sub.trans v.ball_subset))]
  intro x k
  let p := (r.get i).port
  have j : p.chart x ∈ a.chart.target :=
    a.body_sub_target (a.inside_sub (ball_subset_interior v.inside_subset (List.get_mem r i) ⟨x, k, rfl⟩))
  filter_upwards [(p.chart.continuousAt (p.disk_subset_source k)).eventually
      (a.chart.open_target.mem_nhds j)] with w m
  exact congrArg f.chart.symm (a.chart.apply_symm_apply m)

def insertion :
    (collapsedFilling v).Substitution (BallPullback.filling F) where
  L := A
  u := innerOperation v
  t := pullBall f a
  l := []
  r := l.map (BallIsotopy.EnclosingCut.pullSlot f)
  first := by erw [collapsedFilling,holes_filling,SubballCut.slots_collapse];unfold Filling.label DiskReading.Filling.degree;rw [read_inner];rfl
  second := by rw [List.nil_append,holes_filling,v.slots_eq,List.map_append]; exact List.rel_append (children_innerOperation v) (List.forall₂_refl _)
  unchange x i := by
    by_cases h : x ∉ disk 4
    · rw [((collapsedFilling v).valid.outerCollar _ h).self_of_nhds,
          ((BallPullback.filling F).valid.outerCollar _ h).self_of_nhds]
    have j := Metric.ball_subset_closedBall (not_not.mp h)
    have m : f.chart x ∉ a.inside := by
      intro t; apply i; erw [pullBall_eq v.ball_subset, EmbeddedBall.place_inside]
      exact ⟨_, t, f.chart.symm_apply_apply (f.disk_subset_source j)⟩
    erw [collapsedFilling, (corresponds_filling _).pullback_frame x j,
        (corresponds_filling F).pullback_frame x j, (v.frame_collapse_outside _ _ m).self_of_nhds]

  within := by
    erw [pullBall_eq v.ball_subset, EmbeddedBall.place_inside]
    rintro _ ⟨y, ⟨x, i, rfl⟩, rfl⟩
    have h := Metric.ball_subset_closedBall i
    have k := f.body_sub_target (f.inside_sub (v.ball_subset ⟨x, h, rfl⟩))
    have m : f.chart.symm (a.chart x) ∈ disk 4 := by
      obtain ⟨y, p, r⟩ := v.ball_subset ⟨x, h, rfl⟩; rw [←r, f.chart.symm_apply_apply (f.disk_subset_source (Metric.ball_subset_closedBall p))]; exact p
    change ((BallPullback.filling v.inner).sheet.pushforward (a.chart.trans f.chart.symm)).frame _ =
      _
    rw [←FramedSubmanifold.pushforward_pushforward, (corresponds_filling F).pullback_frame _
        (Metric.ball_subset_closedBall m),
      FramedSubmanifold.pushforward_frame _ f.chart.symm (f.chart.mem_source k)]
    rw [show f.chart _ = _ from f.chart.apply_symm_apply k]
    have g :
        ((BallPullback.filling v.inner).sheet.pushforward a.chart).frame (a.chart x) =
          F.frame (a.chart x) :=
      ((corresponds_filling v.inner).frame_germ h).self_of_nhds.symm
    rw [←g]
    change (((BallPullback.filling v.inner).sheet.pushforward a.chart).frame
        (f.chart (f.chart.symm _))).comp _ = _
    rw [f.chart.apply_symm_apply k];rfl

end SubballCut

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

open EulerShift OAI.Topology.AlexanderSpanier OAI.Topology.NeighborhoodRetract

variable {f a : AmbientBall S} {L A : FramedLink} {F : BallFilling f L}

def surface (F : BallFilling f L) := F.sheet.support ∩ F.puncturedRegion

def degree (F : BallFilling f L) :=
  (F.slots.map SeparatingCut.Slot.deg).sum+(0, exteriorShift (surface F))

variable {p : DiskReading.Filling S.ballData L} (h : CorrespondingFilling F p)
  {r : DiskReading.IndexedFilling S.ballData L}

namespace CorrespondingFilling

lemma surface_eq_image {u : DiskReading.IndexedFilling S.ballData L}
    (q : CorrespondingFilling F u.list) :
    surface F = f.chart '' EulerShift.ballSurface u.ball := by
  ext x; constructor
  · rintro ⟨b, ⟨_, i, rfl⟩, n⟩
    have t := mt (q.mem_holes_iff i).mp n
    change _ ∉ slotInteriors (List.ofFn _) at t
    rw [slotInteriors_ofFn] at t
    exact ⟨_, ⟨⟨(q.mem_support_iff i).mpr b, t⟩, i⟩, rfl⟩
  rintro ⟨y, ⟨⟨b, e⟩, i⟩, rfl⟩
  refine ⟨(q.mem_support_iff i).mp b, ⟨_, i, rfl⟩, mt (q.mem_holes_iff i).mpr ?_⟩
  change _ ∉ slotInteriors (List.ofFn _);rw [slotInteriors_ofFn];exact e

lemma eulerCount {u : DiskReading.IndexedFilling S.ballData L} (q : CorrespondingFilling F u.list) :
    HasEuler (surface F) (χ (EulerShift.ballSurface u.ball)) := by
  have s : EulerShift.ballSurface u.ball ⊆ f.chart.source :=
    inter_subset_right.trans f.disk_subset_source
  rw [surface_eq_image q]
  exact hasEuler_homeomorph (f.chart.toOpenPartialHomeomorph.homeomorphOfImageSubsetSource s rfl)
    ⟨ballSurface_finiteCohomology _, rfl⟩

lemma slotDegrees_eq {m : List (DiskReading.Slot S.ballData)} {n : List (SeparatingCut.Slot S)}
    (p : List.Forall₂ (CorrespondingSlot f) m n) :
    n.map SeparatingCut.Slot.deg = m.map DiskReading.Slot.deg := by
  induction p with
  | nil => rfl
  | cons i _ ih => rw[List.map_cons,List.map_cons,ih,i.label_eq]

lemma degree_eq {u : DiskReading.IndexedFilling S.ballData L} (e : HasEulerShift S.ballData)
    (q : CorrespondingFilling F u.list) :
    degree F = u.degree := by
  unfold degree IndexedFilling.degree outputDegree
  rw [e, slotDegrees_eq q.slots_match]
  simp only [IndexedFilling.list, List.map_ofFn, List.sum_ofFn, ballShift, exteriorShift,
      (eulerCount q).2]
  rfl

end CorrespondingFilling

open BallPullback

lemma finiteCohomology_surface (F : BallFilling f L) : FiniteCohomology (surface F) :=
  (CorrespondingFilling.eulerCount (u := operation F) (corresponds_filling F)).1

lemma degree_eq_pullback (e : HasEulerShift S.ballData) (F : BallFilling f L) :
    degree F = (filling F).degree := by
  unfold DiskReading.Filling.degree filling; rw[Filling.list_toIndexed]
  exact CorrespondingFilling.degree_eq e (corresponds_filling (t := F))

namespace SubballCut
variable {r l : List (SeparatingCut.Slot S)}
   (v : SubballCut F r l a A) (j : Bidegree) (x : S.ballData.Label A j)

lemma surface_collapse :
    surface (v.collapse j x) = surface F \ a.inside := by
  rw[surface, surface, puncturedRegion];rw [slots_collapse, holes_cons]
  rw [←exterior_eq F v.slots_eq v.inside_subset]
  ext u; by_cases i : u ∈ a.inside
  · simp [i]
  simp only [mem_inter_iff, ←FramedSubmanifold.frame_ne]
  rw [show (v.collapse j x).sheet.frame u = F.sheet.frame u from (v.frame_collapse_outside j x
        i).self_of_nhds]

lemma surface_inner : surface v.inner = surface F ∩ a.body := by
  rw [surface, puncturedRegion]
  change F.sheet.support ∩ (a.body \ holes r) = _
  rw [←v.cutDomain_eq.2, v.cutDomain_eq.1, ←inter_assoc];rfl

lemma shift_additive [TopologicalSpace.MetrizableSpace S.X] :
    exteriorShift (surface F) = exteriorShift (surface (v.collapse j x))+ exteriorShift
      (surface v.inner) := by
  have q := corresponds_filling v.inner
  rw [show exteriorShift (surface v.inner) = ballShift (operation v.inner).ball from
    congrArg Neg.neg (CorrespondingFilling.eulerCount (u := operation v.inner) q).2]
  apply shift_substitution (A := surface (v.collapse j x)) a _ (v.collapse j x).bound
    (ArityExtension.finiteCohomology_surface _)
  · rw [surface_collapse];exact disjoint_sdiff_right
  · rw [surface_collapse]
    intro y
    let t : a.chart y.val ∈ a.boundary := ⟨_, y.prop, rfl⟩
    have z : a.chart y.val ∈ surface v.inner ↔ y ∈ A.sheet.support := by
      rw[CorrespondingFilling.surface_eq_image (u := operation v.inner) q,
          ← mem_ballSurface_iff (operation v.inner).ball y]
      exact a.chart.injOn_source.mem_image_iff (inter_subset_right.trans a.disk_subset_source)
        (a.disk_subset_source (Metric.sphere_subset_closedBall y.prop))
    rw [←z, surface_inner]
    simp [Set.disjoint_right.mp a.inside_disj_boundary t, a.boundary_sub t]
  · rw [←CorrespondingFilling.surface_eq_image (u := operation v.inner) q, surface_collapse,
        surface_inner]
    ext y
    by_cases h : y ∈ a.inside
    · simp [h, a.inside_sub h]
    simp [h]; exact fun i _ => i

lemma degree_collapse [TopologicalSpace.MetrizableSpace S.X]
    (e : j = degree v.inner) :
    degree (v.collapse j x) = degree F := by
  rw [degree, degree, v.slots_eq, v.slots_collapse, List.map_cons, List.map_append, List.sum_append,
      List.sum_cons,
    v.shift_additive j x]
  let y := exteriorShift (surface (v.collapse j x))
  change j+_+(0, y) = _+(0, y+_)
  rw [e, degree]
  ext <;> simp [inner]; abel

end SubballCut

end

end OAI.Geometry.Skein.ArityExtension
