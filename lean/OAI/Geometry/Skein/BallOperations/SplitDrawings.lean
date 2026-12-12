import OAI.Geometry.Skein.BallOperations.Contraction
import OAI.Geometry.Skein.BallOperations.LowArity

/-!
A separating hyperplane cuts an ordered drawing into two drawings. Their degrees add and
interchanging the sides gives the Koszul sign.
-/

/-! ## A geometric parallel law -/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift
open DiskLabels DiskLabels.Puncture DiskLabels.Restriction
open BallContraction BallContraction.Decomposition

noncomputable section

open Axioms
open _root_.OAI.Geometry.Skein.SeparatingCut (SignedPerm koszulSign)

variable {V : GradedSpaces} {H : BallOperations} {q : Normal} {K A B : FramedLink}

structure SplitsAs (q : Normal)
    (d : DiskReading.Filling H K) (a : DiskReading.Filling H A) (b : DiskReading.Filling H B) :
      Prop where
  inputs : d.holes = a.holes ++ b.holes
  left : ∀ s ∈ a.holes, Axioms.OnOneSide q s.port
  right : ∀ u ∈ b.holes, Axioms.OnOneSide (-q) u.port
  avoidsPlane : ∀ x ∈ closedDisk 4, x ∈ d.sheet.support → q x ≠ 0
  left_frame : ∀ x ∈ closedDisk 4, a.sheet.frame x =
    if q x < 0 then d.sheet.frame x else 0
  right_frame : ∀ x ∈ closedDisk 4, b.sheet.frame x =
    if (-q) x < 0 then d.sheet.frame x else 0

namespace SplitsAs

lemma originalFilling {r : ArityExtension.EvaluationChange H}
    {d : DiskReading.Filling r.ballOperations K} {a : DiskReading.Filling r.ballOperations A}
      {b : DiskReading.Filling r.ballOperations B}
    (s : SplitsAs q d a b) :
    SplitsAs q (r.originalFilling d) (r.originalFilling a) (r.originalFilling b) :=
  ⟨by simp [s.inputs],
    fun _ h => by rw [r.holes_originalFilling] at h
                  obtain ⟨t, m, rfl⟩ := List.mem_map.mp h
                  exact s.left t m,
    fun _ h => by rw [r.holes_originalFilling] at h
                  obtain ⟨t, m, rfl⟩ := List.mem_map.mp h
                  exact s.right t m, s.avoidsPlane, s.left_frame, s.right_frame⟩

variable {d : DiskReading.Filling H K} {a : DiskReading.Filling H A} {b : DiskReading.Filling H B}
variable (p : SplitsAs q d a b)
include p

lemma swapPerm :
    SignedPerm DiskReading.Slot.h d.holes (b.holes++a.holes)
      (koszulSign a.degree.1 b.degree.1) := by
  rw [p.inputs, ← a.h_degree, ← b.h_degree]
  exact SignedPerm.block DiskReading.Slot.h _ _

lemma swap : SplitsAs (-q) (d.perm _ p.swapPerm.perm) b a := by
  refine ⟨rfl, p.right, (neg_neg q).symm ▸ p.left, ?_, p.right_frame,
      (neg_neg q).symm ▸ p.left_frame⟩
  exact fun x h k => neg_ne_zero.mpr (p.avoidsPlane _ h k)

lemma left_frame_germ (x) (i : x ∈ disk 4) (j : q x < 0) :
    a.sheet.frame =ᶠ[𝓝 x] d.sheet.frame := by
  filter_upwards [q.continuous.continuousAt.eventually (Iio_mem_nhds j),
      Metric.isOpen_ball.mem_nhds i] with x h k
  exact (p.left_frame _ (Metric.ball_subset_closedBall k)).trans (ite_eq_left h)

lemma left_body_subset : a.body ⊆ {x|q x < 0} := by
  intro x s
  by_contra j
  exact a.sheet.frame_ne.mpr s.1.1 ((p.left_frame _ s.2).trans (ite_eq_right j))

lemma right_pos {x} (i : x ∈ b.body) : (-q) x < 0 := p.swap.left_body_subset i

lemma disjoint : Disjoint a.body b.body :=
  disjoint_left.mpr fun _ h k => not_both_negative (p.left_body_subset h) (p.right_pos k)

lemma left_body_subset_whole : a.body ⊆ d.body := by
    intro x h
    refine ⟨⟨d.sheet.frame_ne.mp ?_, ?_⟩, h.2⟩
    · rw [← (p.left_frame _ h.2).trans (ite_eq_left (show q x < 0 from p.left_body_subset h))]
      exact a.sheet.frame_ne.mpr h.1.1
    rw [p.inputs, slotInteriors_append]
    exact fun k => k.elim h.1.2 (fun c => by
      obtain ⟨u, j, w⟩ := slotInteriors_mem.mp c
      exact not_both_negative (p.left_body_subset h) (p.right u j _ (u.port.inside_sub w)))

lemma body_union : d.body = a.body ∪ b.body := by
  let u := d.perm _ p.swapPerm.perm
  have v : u.body = d.body := by
    have w : slotInteriors u.holes = slotInteriors d.holes := by
      rw [p.inputs, slotInteriors_append, union_comm]; exact slotInteriors_append ..
    rw [Filling.body, w]; rfl
  apply Subset.antisymm _ (union_subset p.left_body_subset_whole
    (Subset.trans p.swap.left_body_subset_whole v.subset))
  intro x h
  have i := h.1.2
  rw [p.inputs, slotInteriors_append] at i
  rcases (p.avoidsPlane _ h.2 h.1.1).lt_or_gt with j | j
  · exact .inl ⟨⟨a.sheet.frame_ne.mp <|
      Ne.symm (Ne.symm (d.sheet.frame_ne.mpr h.1.1) |>.trans_eq
        ((p.left_frame _ h.2).trans (ite_eq_left j)).symm), mt Or.inl i⟩, h.2⟩
  exact .inr ⟨⟨b.sheet.frame_ne.mp <|
      Ne.symm (Ne.symm (d.sheet.frame_ne.mpr h.1.1) |>.trans_eq
        ((p.right_frame _ h.2).trans (ite_eq_left (neg_lt_zero.mpr j))).symm), mt Or.inr i⟩, h.2⟩

lemma degree_add (g : HasEulerShift H) :
    d.degree = a.degree + b.degree := by
  have c := Topology.AlexanderSpanier.hasEuler_union a.body_compact b.body_compact
    (n := Topology.AlexanderSpanier.χ a.body) (m := Topology.AlexanderSpanier.χ b.body)
    ⟨(script_body a).symm ▸ ballSurface_finiteCohomology a.toIndexed.ball, rfl⟩
    ⟨(script_body b).symm ▸ ballSurface_finiteCohomology b.toIndexed.ball, rfl⟩
    (k := 0)
    ((disjoint_iff_inter_eq_empty.mp p.disjoint).symm ▸ Topology.AlexanderSpanier.hasEuler_empty)
  rw[degree_surface d g, degree_surface a g, degree_surface b g, p.inputs, List.map_append,
      List.sum_append, p.body_union,
    c.2, sub_zero,
    show ((0, -(Topology.AlexanderSpanier.χ a.body+Topology.AlexanderSpanier.χ b.body)) :
        Bidegree) = (0, -Topology.AlexanderSpanier.χ a.body)+(0,
        -Topology.AlexanderSpanier.χ b.body)
      from Prod.ext rfl (by simp [add_comm])]
  abel

end SplitsAs

end

end OAI.Geometry.Skein.BallOperations

/-! Keep precisely the geometry needed for disjoint-union, including when enclosing zero or many
slots. No assumption. -/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift
open DiskLabels DiskLabels.Puncture DiskLabels.Restriction
open BallContraction BallContraction.Decomposition

noncomputable section

open Axioms
variable {V : GradedSpaces} {H : BallOperations} {q : Normal} {K A B : FramedLink}
    {d : DiskReading.Filling H K} {a : DiskReading.Filling H A} {b : DiskReading.Filling H B}

namespace SplitsAs

/-- Open half. -/
def halfBall (q : Normal) := {x ∈ disk 4| q x < 0}

lemma isConnected_halfBall (t : q ≠ 0) : IsConnected (halfBall q) := by
  refine ⟨?_, ((convex_ball _ _).inter ((convex_Iio (0 : ℝ)).linear_preimage
          q.toLinearMap)).isPreconnected⟩
  have g : ∃ x : AmbientSpace, q x < 0 := by
    by_contra! y
    exact t (ContinuousLinearMap.ext fun x => le_antisymm (by simpa using y (-x)) (y _))
  obtain ⟨x, h⟩ := g
  have m := Continuous.continuousAt (show Continuous (fun t : ℝ => t • x)
      from continuous_id.smul continuous_const) (x := 0) |>.eventually
      (EnclosingBall.isOpen_disk.mem_nhds (show (0 : ℝ) • x ∈ disk 4 from (by simp)))
  obtain ⟨y, u, v⟩ := Filter.nonempty_of_mem (inter_mem
    (self_mem_nhdsWithin : Ioi 0∈𝓝[>] (0 : ℝ)) (mem_nhdsWithin_of_mem_nhds m))
  exact ⟨y • x, v, (show q (y • x) < 0 from (by rw [map_smul]; exact mul_neg_of_pos_of_neg u h))⟩

variable (p : SplitsAs q d a b)
include p

lemma exists_enclosing_ball (t : q ≠ 0) :
    ∃ c L, Within c L a.holes b.holes d ∧ OnOneSide q c :=
  (EnclosingBall.exists_enclosure_in d (V := halfBall q) inter_subset_left
    (EnclosingBall.isOpen_disk.inter (isOpen_Iio.preimage q.continuous))
    (isConnected_halfBall t)
    (List.Perm.of_eq p.inputs)
    (fun _ i => by
      obtain ⟨s, h, j⟩ := mem_iUnion₂.mp i
      exact ⟨Substitution.bodies_subset_disk _ i, p.left s h _ j⟩)
    (disjoint_left.mpr fun _ i h => by
      obtain ⟨s, j, k⟩ := mem_iUnion₂.mp h
      exact not_both_negative i.2 (p.right s j _ k)) )|>.imp fun _ w => w.imp fun _ h => ⟨h.1, fun _ i => (h.2 i).2⟩

variable {c L} (i : Within c L a.holes b.holes d) (s : OnOneSide q c)
include i s

lemma encloses_left : Within c L a.holes [] a where
  in_disk := i.in_disk
  holes := by simp
  holes_subset_inside := i.holes_subset_inside
  apart := by simp [holeBodies]
  on_rim _ j := (p.left_frame_germ _ (i.in_disk (c.boundary_sub j)) (s _ (c.boundary_sub j))).trans
    (i.on_rim _ j)

variable (u : Within c L a.holes [] a)

lemma restrictions_eq :
    i.restrictedDiagram = u.restrictedDiagram := by
  refine Filling.ext (by rw [Decomposition.restricted_inputs, Decomposition.restricted_inputs])
      (FramedSubmanifold.ext_frame _ _ ?_)

  funext x
  by_cases w : x ∈ disk 4; swap
  · exact ((i.restrictedDiagram.valid.outerCollar _ w).trans
        (u.restrictedDiagram.valid.outerCollar _ w).symm).self_of_nhds
  let g := Metric.ball_subset_closedBall w
  have v := c.disk_subset_source g
  rw [(rim_frame i g).self_of_nhds, (rim_frame u g).self_of_nhds,
      d.sheet.pushforward_frame c.chart.symm v, a.sheet.pushforward_frame c.chart.symm v]
  exact congrArg (ContinuousLinearMap.comp · _)
    (p.left_frame_germ _ (i.in_disk (mem_image_of_mem _ g)) (s _ (mem_image_of_mem _ g))).self_of_nhds.symm

lemma contract {j} (v : H.Label L j) :
    SplitsAs q (Decomposition.insertParent i v) (Decomposition.insertParent u v) b := by
  let e := Decomposition.insertParent i v
  have h (x) (t : ¬q x < 0) :
      e.sheet.frame x = d.sheet.frame x :=
    (Decomposition.outerSheet_exterior i _ (fun p => t (s _ (c.inside_sub p)))).self_of_nhds
  refine ⟨rfl, fun _ w => ?_, p.right, fun x r j k => ?_, fun x r => ?_, fun x r => ?_⟩
  · rw[List.mem_singleton.mp w]
    exact s
  · have l : x ∈ d.sheet.support := d.sheet.frame_ne.mp
      (Eq.mpr (congrArg (· ≠ 0) (h x (by simp [k])).symm) (e.sheet.frame_ne.mpr j))
    exact p.avoidsPlane _ r l k

  · by_cases n : x ∈ c.inside
    · change (Decomposition.outerSheet u).frame x = if _ then (Decomposition.outerSheet i).frame x
        else 0
      rw [(outerSheet_interior i _ (c.inside_sub n)).self_of_nhds,
          (outerSheet_interior u _ (c.inside_sub n)).self_of_nhds,
          ite_eq_left (s _ (c.inside_sub n))]
    change (Decomposition.outerSheet u).frame x = if _ then (Decomposition.outerSheet i).frame x
      else 0
    rw [(outerSheet_exterior i _ n).self_of_nhds, (outerSheet_exterior u _ n).self_of_nhds]
    exact p.left_frame _ r
  rw [p.right_frame _ r]
  split
  · next m => exact (h _ (fun j => not_both_negative j m)).symm
  · rfl

omit i s
lemma exists_reduction (t : q ≠ 0) (σ : DiskReading.EvaluationLaws H) :
    ∃ d' a', SplitsAs q d' a' b ∧ a'.holes.length = 1 ∧ a.evaluation = a'.evaluation ∧
      d.evaluation = d'.evaluation := by
  obtain ⟨c, L, i, s⟩ := p.exists_enclosing_ball t
  have u := p.encloses_left i s
  refine ⟨_, _, p.contract i s u (u.restrictedDiagram.label), rfl,
      (ParallelProduct.evaluation_contract σ u (List.append_nil _).symm).symm, ?_⟩
  have h :
      Decomposition.insertParent i (i.restrictedDiagram.label) = Decomposition.insertParent i
        (u.restrictedDiagram.label) :=
    congrArg (fun s : DiskReading.Filling H L => Decomposition.insertParent i (s.label)) (p.restrictions_eq i s u)
  exact h ▸ (ParallelProduct.evaluation_contract σ i p.inputs).symm

end SplitsAs

end

end OAI.Geometry.Skein.BallOperations

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift
open DiskLabels DiskLabels.Puncture DiskLabels.Restriction
open BallContraction BallContraction.Decomposition
open _root_.OAI.Geometry.Skein.ArityExtension (AvoidsEquator negativeLink)

noncomputable section

open Axioms
variable {K L R : FramedLink} {H : BallOperations} {q : Axioms.Normal}

structure OrderedCut (s : DiskReading.Filling H K) (q : Axioms.Normal) (l r : List (Slot H)) :
    Prop where
  inputs : s.holes = l++r
  left : ∀ t ∈ l, OnOneSide q t.port
  right : ∀ t ∈ r, OnOneSide (-q) t.port
  avoidsPlane : ∀ x ∈ closedDisk 4, x ∈ s.sheet.support → q x ≠ 0

namespace OrderedCut

lemma cone_eq (p : AvoidsEquator q K) (x) :
    (negativeLink q K).cone.frame x =
      if q x < 0 then K.cone.frame x else 0 := by
  rcases eq_or_ne x 0 with rfl|v
  · rw [FramedSubmanifold.frame_zero_off_support _ _ (FramedLink.zero_not_mem_cone _),
        map_zero, ite_eq_right (lt_irrefl _)]
  obtain ⟨⟨t, z⟩, rfl⟩ : ∃ h, RadialCoordinates.radial h = x :=
    ⟨_, RadialCoordinates.radial.apply_symm_apply v⟩
  ext w : 1
  obtain ⟨b, hb⟩ := (RadialCoordinates.radial.tangentIso (x := (t, z)) (by trivial)).surjective w

  erw [←hb, tangentIso_apply, FramedLink.cone_frame (negativeLink q K) t z b, ArityExtension.frame_negativeLink p]
  simp only [show q (RadialCoordinates.radial (t, z)) < 0 ↔ ArityExtension.boundaryHeight q z < 0 by
      simpa [RadialCoordinates.radial_apply, ArityExtension.boundaryHeight] using
        (mul_lt_mul_iff_right₀ (Real.exp_pos t) (b := q z.val) (c := 0))]
  split_ifs
  · exact (FramedLink.cone_frame ..).symm
  · rfl

variable {s : DiskReading.Filling H K} {l r : List (Slot H)} (p : OrderedCut s q l r)
include p

lemma splits : AvoidsEquator q K := by
  intro x h
  refine p.avoidsPlane _ (Metric.sphere_subset_closedBall x.prop) ?_
  rw [←FramedSubmanifold.frame_ne, (s.valid.outerCollar _
        (disjoint_left.mp Metric.sphere_disjoint_ball
      x.prop)).self_of_nhds, FramedSubmanifold.frame_ne]
  simpa [RadialCoordinates.radial_apply] using (K.cone_radial 0 x).mpr h

lemma rimSplit (u : q ≠ 0) : RimSplit q K (negativeLink q K) (negativeLink (-q) K) :=
  ⟨u, p.splits, rfl, rfl⟩

def swapScript : DiskReading.Filling H K :=
  s.perm (r++l) ((List.Perm.of_eq p.inputs).trans List.perm_append_comm)

lemma swap : OrderedCut p.swapScript (-q) r l :=
  ⟨rfl, p.right, (neg_neg q).symm ▸ p.left, fun _ i w =>
    neg_ne_zero.mpr (p.avoidsPlane _ i w)⟩

def restrictedSheet (_ : OrderedCut s q l r) :=
  s.sheet.onOpen {x|q x < 0} (isOpen_Iio.preimage q.continuous)

lemma restricted_frame (x) :
    p.restrictedSheet.frame x =
      if q x < 0 then s.sheet.frame x else 0 := by
  dsimp only [restrictedSheet]
  split
  · exact FramedSubmanifold.onOpen_frame _ _ _ (by assumption)
  · exact FramedSubmanifold.onOpen_frame_not _ _ _ (by assumption)

lemma admissible :
    IsFilling (negativeLink q K) l p.restrictedSheet where
  apart := (List.pairwise_append.mp (p.inputs ▸ s.valid.apart)).1
  fits t i := s.valid.fits t (p.inputs.symm ▸ List.mem_append.mpr (Or.inl i))
  matching t i := by
    apply Slot.Matches.congr t (s.valid.matching t (p.inputs.symm ▸ List.mem_append.mpr (Or.inl i)))
    exact fun x h => ((q.continuous.continuousAt.eventually (Iio_mem_nhds (p.left t i x h))).mono
      fun z k => ((p.restricted_frame z).trans (ite_eq_left k)).symm)
  outerCollar x h := (s.valid.outerCollar _ h).mono fun z i => by
    rw[cone_eq p.splits _, p.restricted_frame]; split
    · exact i
    · rfl
  compact := by

    have z : p.restrictedSheet.support∩(slotInteriors l)ᶜ∩closedDisk 4 =
        s.body ∩ {x|q x ≤ 0} := by
      erw [restrictedSheet, FramedSubmanifold.onOpen_support, Filling.body, p.inputs,
          slotInteriors_append]
      ext x
      exact ⟨fun ⟨⟨⟨i, h⟩, j⟩, k⟩ => ⟨⟨⟨h, fun w => w.elim j (fun t => by
          obtain ⟨m, y, u⟩ := slotInteriors_mem.mp t
          exact not_both_negative i (p.right m y _ (m.port.inside_sub u)))⟩, k⟩, le_of_lt (show q x < 0 from i)⟩,
        fun ⟨⟨⟨h, u⟩, g⟩, j⟩ => ⟨⟨⟨lt_of_le_of_ne j (p.avoidsPlane _ g h), h⟩, mt Or.inl u⟩, g⟩⟩
    exact z.symm ▸ s.body_compact.inter_right (isClosed_Iic.preimage q.continuous)

def leftScript := DiskReading.Filling.mk _ _ p.admissible

def rightScript := leftScript p.swap

theorem splitsAs :
    SplitsAs q s p.leftScript p.rightScript :=
  ⟨p.inputs, p.left, p.right, p.avoidsPlane, fun x _ => p.restricted_frame x,
      fun x _ => p.swap.restricted_frame x⟩

omit p

variable (s)
open _root_.OAI.Geometry.Skein.SeparatingCut (SignedPerm koszulSign)

lemma exists_sorted (i : ∀ t ∈ s.holes, ∀ x ∈ t.port.body, q x ≠ 0)
    (j : ∀ x ∈ s.body, q x ≠ 0) :
    ∃ l r c, ∃ e : SignedPerm DiskReading.Slot.h s.holes (l++r) c,
      OrderedCut (s.perm _ e.perm) q l r := by
  have one : ∀ t ∈ s.holes, Axioms.OnOneSide q t.port ∨ Axioms.OnOneSide (-q) t.port :=
    fun t h =>
      (EnclosingBall.isPreconnected_body _).subset_or_subset
        (show IsOpen {x|q x<0} from isOpen_Iio.preimage q.continuous)
        (show IsOpen {x|(-q) x<0} from isOpen_Iio.preimage (-q).continuous)
        (disjoint_left.mpr fun _ j k => not_both_negative j k) fun _ z =>
          (i t h _ z).lt_or_gt.imp id neg_lt_zero.mpr
  classical
  let f (t : DiskReading.Slot H) := decide (Axioms.OnOneSide q t.port)
  let x := s.holes.filter f
  let y := s.holes.filter (!f ·)

  obtain ⟨c, e⟩ := SignedPerm.of_perm DiskReading.Slot.h (List.filter_append_perm f s.holes).symm
  refine ⟨x, y, c, e, rfl,
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2, fun t h =>
      (one t (List.mem_filter.mp h).1).resolve_left (of_decide_eq_false (by
        simpa [f] using (List.mem_filter.mp h).2)), fun u h k => ?_⟩
  by_cases g : u ∈ slotInteriors s.holes
  · obtain ⟨t, m, l⟩ := slotInteriors_mem.mp g
    exact i t m _ (t.port.inside_sub l)
  exact j _ ⟨⟨k, g⟩, h⟩

end OrderedCut

end

end OAI.Geometry.Skein.BallOperations

/-! Actual frame-by-frame assembly. -/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift
open DiskLabels DiskLabels.Puncture DiskLabels.Restriction
open BallContraction BallContraction.Decomposition

noncomputable section

open Axioms
variable {K A B : FramedLink} {H : BallOperations} {q : Normal}
    {a : DiskReading.Filling H A} {b : DiskReading.Filling H B}

structure LiesOnSide (q : Normal) {L : FramedLink} (a : DiskReading.Filling H L) : Prop where
  inputs : ∀ s ∈ a.holes, OnOneSide q s.port
  sheet : Separated q a.sheet

lemma liesOnSide {d : DiskReading.Filling H K}
    (p : SplitsAs q d a b) (e : RimSplit q K A B) :
    LiesOnSide q a := by
  refine ⟨p.left, fun x h => ?_⟩
  refine of_not_not fun j => a.sheet.frame_ne.mpr h ?_
  by_cases i : x ∈ closedDisk 4
  · exact (p.left_frame x i).trans (ite_eq_right j)
  rw [(a.valid.outerCollar x (mt (fun k => Metric.ball_subset_closedBall k) i)).self_of_nhds,
    ←e.left, OrderedCut.cone_eq e.separated, ite_eq_right j]

namespace LiesOnSide
variable (s : LiesOnSide q a) (t : LiesOnSide (-q) b) (e : RimSplit q K A B)

def pair : DiskReading.Filling H K where
  holes := a.holes ++ b.holes
  sheet := s.sheet.union t.sheet
  valid := by

    refine ⟨?_, fun x i => ?_, fun x i => ?_, fun x i => ?_, ?_⟩
    · exact List.pairwise_append.mpr ⟨a.valid.apart, b.valid.apart, fun u h v k =>
        disjoint_left.mpr fun _ l r => not_both_negative (s.inputs u h _ l) (t.inputs v k _ r)⟩
    · exact (List.mem_append.mp i).elim (a.valid.fits x) (b.valid.fits x)
    · rcases List.mem_append.mp i with i|i
      · apply Slot.Matches.congr x (a.valid.matching _ i)
        exact fun y h => (t.sheet.by_left (s.inputs _ i y h)).symm
      apply Slot.Matches.congr x (b.valid.matching _ i)
      exact fun y h => (s.sheet.by_right (t.inputs _ i y h)).symm
    · rw [←e.cone_add]
      exact (a.valid.outerCollar _ i).add (b.valid.outerCollar _ i)

    rw [s.sheet.support t.sheet _ rfl, slotInteriors_append]
    convert a.body_compact.union b.body_compact using 1
    ext x
    have w : x ∈ a.sheet.support → x ∉ slotInteriors b.holes := fun h k => by
      obtain ⟨v, i, j⟩ := slotInteriors_mem.mp k
      exact not_both_negative (s.sheet _ h) (t.inputs v i _ (v.port.inside_sub j))
    have y : x ∈ b.sheet.support → x ∉ slotInteriors a.holes := fun h k => by
      obtain ⟨v, i, j⟩ := slotInteriors_mem.mp k
      exact not_both_negative (s.inputs v i _ (v.port.inside_sub j)) (t.sheet _ h)
    rw [Filling.body, Filling.body]
    simp only [mem_inter_iff, mem_compl_iff, mem_union]
    tauto

lemma splitsAs_pair : SplitsAs q (s.pair t e) a b := by
  refine ⟨rfl, s.inputs, t.inputs, fun _ _ w => ?_, fun x _ => ?_, fun x _ => ?_⟩
  · rw[s.sheet.support t.sheet _ rfl] at w
    exact w.elim (fun h => (s.sheet _ h).ne)
      (fun h => (neg_lt_zero.mp (t.sheet _ h)).ne')
  · split
    · next i => exact (t.sheet.by_left i).symm.self_of_nhds
    exact a.sheet.frame_zero_off_support _ (mt (s.sheet x) (by assumption))
  split
  · next i => exact (s.sheet.by_right i).symm.self_of_nhds
  exact b.sheet.frame_zero_off_support _ (mt (t.sheet x) (by assumption))

end LiesOnSide

end

end OAI.Geometry.Skein.BallOperations
