import OAI.Geometry.Skein.PlanarQuotient
import OAI.Geometry.Skein.SignedDisk.MovieMap.BasedTangles
import OAI.Geometry.Skein.SignedDisk.MovieMap.Padding

/-!
Ordered boundary configurations admit monotone connectors with blackboard framing.
-/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

variable {J K E F : Type}
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A B C : OrientedBoundary}

variable {p q r : Boundary} {X Y Z : BasedTangle p q}

def compatibleSign (b : Bool) (f : TransversePlane →L[ℝ] TransversePlane) :=
  if b then (f (1, 0)).2 < 0 else 0 < (f (1, 0)).2

namespace Blackboard

variable {f g : TransversePlane →L[ℝ] TransversePlane} {b : Bool}

lemma compatibleSign_iff (h : Blackboard f) :
    compatibleSign b f ↔ (if b then 0 < f.toLinearMap.det else f.toLinearMap.det < 0) := by
  have a : f.toLinearMap.det = -((f (1, 0)).2 * (f (0, 1)).1) := by
    rw [det_plane]
    change (f (1, 0)).1 * (f (0, 1)).2 - _ = _
    rw [h.2, mul_zero, zero_sub]; rfl
  unfold compatibleSign; rw [a]
  cases b
  · simp [mul_pos_iff_of_pos_right h.1]
  · simp [mul_neg_iff, h.1, not_lt.mpr h.1.le]

lemma mixed (h : Blackboard f) (k : Blackboard g) (t) : Blackboard (mix f g t) :=
  ⟨lt_of_eq_of_lt (mix_self (0 : ℝ) t).symm (mix_lt h.1 k.1 t),
    by
      change mix (f (0, 1)).2 (g (0, 1)).2 t = _
      rw [h.2, k.2, mix_self]⟩

lemma compatibleSign_mixed (h : compatibleSign b f) (k : compatibleSign b g) (t) :
    compatibleSign b (mix f g t) := by
  cases b
  · exact lt_of_eq_of_lt (mix_self (0 : ℝ) t).symm
      (mix_lt (show 0 < (f (1, 0)).2 from h) (show 0 < (g (1, 0)).2 from k) t)
  · exact lt_of_lt_of_eq

      (mix_lt (show (f (1, 0)).2 < 0 from h) (show (g (1, 0)).2 < 0 from k) t)
      (mix_self (0 : ℝ) t)

end Blackboard

def signedFrame (b : Bool) : TransversePlane →L[ℝ] TransversePlane :=
  let y := ContinuousLinearMap.fst ℝ ℝ ℝ
  (ContinuousLinearMap.snd ..).prod (if b then -y else y)

lemma signedFrame_blackboard (b) : Blackboard (signedFrame b) := by
  cases b <;> simp [Blackboard, signedFrame]

lemma signedFrame_compatibleSign (b) : compatibleSign b (signedFrame b) := by
  cases b <;> simp [compatibleSign, signedFrame]

@[ext] structure OrderedEnds (A : OrientedBoundary) extends Ends A where
  hasBlackboardEnds : ∀ v ∈ support field, Blackboard (field v)
  inDisk : support field ⊆ openDisk

def OrderedEnds.boundary (x : OrderedEnds A) : Boundary :=
  ⟨_, x.toEnds, x.hasBlackboardEnds, x.inDisk⟩

def Boundary.orderedEnds (p : Boundary) (a : p.boundary = A) : OrderedEnds A :=
  ⟨p.endsOfBoundaryEq a, p.hasBlackboardEnds, p.inDisk⟩

namespace OrderedEnds

lemma via {x y : OrderedEnds A} (p : ∀ i, x.pts i = y.pts i)
    (q : ∀ i, x.frameAt i = y.frameAt i) : x = y :=
  OrderedEnds.ext (congrArg Ends.field (Ends.via_frameAt (funext p) (funext q)))

lemma blackboard (x : OrderedEnds A) (i) : Blackboard (x.frameAt i) :=
  x.hasBlackboardEnds _ (x.support_pt i)

lemma char (x : OrderedEnds A) (i) : compatibleSign (A.directions i) (x.frameAt i) :=
  (x.blackboard i).compatibleSign_iff.mpr (x.toEnds.char i)

lemma inside (x : OrderedEnds A) (i) : x.pts i ∈ openDisk := x.inDisk (x.support_pt i)

lemma make (pts : Fin A.n → TransversePlane) (pen : Fin A.n → TransversePlane →L[ℝ] TransversePlane)
    (h : StrictMono (fun i => (pts i).1))
    (b : ∀ i, Blackboard (pen i)) (c : ∀ i, compatibleSign (A.directions i) (pen i))
    (w : ∀ i, pts i ∈ openDisk) :
    ∃ x : OrderedEnds A, x.pts = pts ∧ x.frameAt = pen := by
  let f := Ends.build pts pen h fun i => (b i).compatibleSign_iff.mp (c i)
  have e (i) : f.field (pts i) = pen i :=
    Ends.pointField_apply (fun _ _ e => h.injective (congrArg Prod.fst e)) _ i
  have p : f.pts = pts := f.identify h fun i => by
    rw [mem_support, e]
    intro k; have a := (b i).1
    rw [k] at a; exact lt_irrefl _ a
  refine ⟨⟨f, ?_, ?_⟩, p, ?_⟩
  · rw [f.marked, p]
    rintro _ ⟨i, rfl⟩; rw [e]; exact b i
  · rw [f.marked, p]; exact range_subset_iff.mpr w
  · funext i; change f.field (f.pts i) = _
    rw [p, e]

variable (x y : OrderedEnds A) (t : ℝ)

lemma middle : ∃ z : OrderedEnds A, z.pts = (fun i => mix (x.pts i) (y.pts i) t) ∧
    z.frameAt = (fun i => mix (x.frameAt i) (y.frameAt i) t) :=
  make _ _ (fun _ _ h => mix_lt (x.increasing h) (y.increasing h) t)
    (fun i => (x.blackboard i).mixed (y.blackboard i) t)
    (fun i => Blackboard.compatibleSign_mixed (x.char i) (y.char i) t)

    (fun i => openDisk_convex (x.inside i) (y.inside i)
      (sub_nonneg.mpr (weight_mem t).2) (weight_mem t).1 (sub_add_cancel ..))

def blend := (x.middle y t).choose

lemma blend_pts (i) : (x.blend y t).pts i = mix (x.pts i) (y.pts i) t :=
  congrFun (x.middle y t).choose_spec.1 i

lemma blend_frameAt (i) : (x.blend y t).frameAt i = mix (x.frameAt i) (y.frameAt i) t :=
  congrFun (x.middle y t).choose_spec.2 i

lemma blend_left : x.blend y (-1) = x :=
  OrderedEnds.via (fun _ => by rw [blend_pts, mix_left]) (fun _ => by rw [blend_frameAt, mix_left])

lemma blend_right : x.blend y 1 = y :=
  OrderedEnds.via (fun _ => by rw [blend_pts, mix_right])
    (fun _ => by rw [blend_frameAt, mix_right])

lemma blend_self : x.blend x t = x :=
  OrderedEnds.via (fun _ => by rw [blend_pts, mix_self]) (fun _ => by rw [blend_frameAt, mix_self])

lemma blend_orderedSlices (b) :
    ∀ᶠ s in endFilter b, ∀ x y : OrderedEnds A, x.blend y s = x.blend y (endpt b) := by
  filter_upwards [mix_orderedSlices (E := TransversePlane) b, mix_orderedSlices
      (E := TransversePlane →L[ℝ] TransversePlane) b] with s h k x y
  exact OrderedEnds.via (fun _ => by rw [blend_pts, blend_pts, h])
    (fun _ => by rw [blend_frameAt, blend_frameAt, k])

abbrev plot (u : J → OrderedEnds A) := Ends.plot (fun i => (u i).toEnds)

lemma plot.blend [CompleteSpace J] {u v : J → OrderedEnds A}
    (h : plot u) (k : plot v) {w : J → ℝ} (d : ContDiff ℝ ∞ w) :
    plot (fun i => (u i).blend (v i) (w i)) := by
  let a := fun i => (u i).blend (v i) (w i)
  refine Ends.via _ (fun i => (a i).pts)
    (fun i => (a i).marked) (fun i => (a i).injective) ?_ ?_
      ⟨_, isCompact_closedBall 0 1, fun i j => openDisk_ball ((a i).inside j)⟩
  · intro j; simp only [a, blend_pts]
    exact smooth_mix (Ends.plot.pts h j) (Ends.plot.pts k j) d
  · intro j; change ContDiff ℝ ∞ (fun i => (a i).frameAt j)
    simp only [a, blend_frameAt]
    exact smooth_mix (Ends.plot.frameAt h j) (Ends.plot.frameAt k j) d

lemma atom (b : Bool) : Nonempty (OrderedEnds ⟨1, fun _ => b⟩) := by
  obtain ⟨z, _, _⟩ := make (A := ⟨1, fun _ => b⟩) (fun _ => (0, 0)) (fun _ => signedFrame b)
    (fun {i j} h => (h.ne (Subsingleton.elim (α := Fin 1) _ _)).elim)
    (fun _ => signedFrame_blackboard _) (fun _ => signedFrame_compatibleSign _)
    (fun _ => by change (0 : ℝ)^2 + 0^2 < 1; norm_num)
  exact ⟨z⟩

end OrderedEnds

lemma Boundary.row_onto : Surjective row := by
  intro w; induction w with
  | nil => exact ⟨empty,rfl⟩
  | cons b w h =>
    obtain ⟨p, rfl⟩ := h
    obtain ⟨z⟩ := OrderedEnds.atom b
    exact ⟨z.boundary.join p .mid, z.boundary.row_join p .mid⟩

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

variable {J K E F : Type}
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A B C : OrientedBoundary}

variable {p q r : Boundary} {X Y Z : BasedTangle p q}

structure BoundaryConnector (X : BasedTangle p q) : Prop where
  via : PreservesOrder X.field p.boundary
  blackboard : ∀ t, ∀ v ∈ support (restrict X.field t), Blackboard (restrict X.field t v)

namespace BoundaryConnector

lemma strand (p : Boundary) : BoundaryConnector p.strand :=
  ⟨p.ends.edge.via, fun _ => p.hasBlackboardEnds⟩

lemma boundary_eq (h : BoundaryConnector X) : p.boundary = q.boundary :=
  HasBoundary.unique (h.via 1).1 X.east

lemma transverseSlices (h : BoundaryConnector X) : TransverseSlices X.field := h.via.transverseSlice

lemma place (h : BoundaryConnector X) (a : DiskPlacement) : BoundaryConnector (X.place a) :=
  ⟨a.via_strand h.via, fun t _ m => (h.blackboard t _ (a.support_dot.mp m)).comp _⟩

lemma pair {s : Boundary} {U : BasedTangle r s}
    (h : BoundaryConnector X) (k : BoundaryConnector U) (d : X.lower U) : BoundaryConnector
      (X.pair U d) :=
  ⟨h.via.add k.via d.apart d.edge, fun t v m => by
    let z := (d.edge t).apart
    change Blackboard ((restrict X.field t + restrict U.field t) v)
    change v ∈ support (restrict X.field t + restrict U.field t) at m
    rcases Apart.add_sub m with l|r
    · rw [z.fst l]; exact h.blackboard _ _ l
    · rw [z.snd r]; exact k.blackboard _ _ r⟩

lemma join {s : Boundary} {U : BasedTangle r s}
    (h : BoundaryConnector X) (k : BoundaryConnector U) (a : OrderedPlacements) :
      BoundaryConnector (X.join U a) :=
  (h.place a.low).pair (k.place a.high) _

lemma fit (h : BoundaryConnector X) (a : Subinterval) : BoundaryConnector (X.fit a) :=
  ⟨h.via.send _, by
    change ∀ t, ∀ v ∈ support (restrict (a.send X.field) t),
      Blackboard (restrict (a.send X.field) t v)
    intro t; rw [Scale.restrict_send]; exact h.blackboard _⟩

lemma stack {U : BasedTangle q r}
    (h : BoundaryConnector X) (k : BoundaryConnector U) (a : AdjacentIntervals) :
      BoundaryConnector (X.stack U a) := by
  have m := tangle_mate _ _ (X.meets U)
  refine ⟨h.via.join (h.boundary_eq.symm ▸ k.via) m _, ?_⟩
  intro t
  rcases m.either a t with e|e
  · have g : restrict (X.stack U a).field t = restrict (X.fit a.left).field t :=
      funext fun v => congrArg (· ∘L .inr ℝ ℝ TransversePlane) (e v)
    rw [g]; exact (h.fit a.left).blackboard _
  · have g : restrict (X.stack U a).field t = restrict (U.fit a.right).field t :=
      funext fun v => congrArg (· ∘L .inr ℝ ℝ TransversePlane) (e v)
    rw [g]; exact (k.fit a.right).blackboard _

def step (h : BoundaryConnector X) (t : ℝ) : OrderedEnds p.boundary :=
  ⟨⟨_, (h.via t).1⟩, h.blackboard t, fun _ m => X.inDisk (support_restrict m)⟩

lemma steps (h : BoundaryConnector X) : OrderedEnds.plot h.step :=
  X.tangleFamily.toBoundedFamily.restrict (view := id) contDiff_id h.transverseSlices

lemma pauses (h : BoundaryConnector X) : Still h.step :=
  fun b => (X.tangleFamily.productEnds.rays b).mono fun _ k => OrderedEnds.ext (k 0).eq

end BoundaryConnector

namespace OrderedEnds

lemma lift_tangleFamily {u : J × ℝ → OrderedEnds A} (h : plot u) (k : Pause u) :
    TangleFamily (fun i => liftField (fun t => (u (i, t)).field)) :=
  ⟨h.lift, h.regularFamily.lift_productEnds fun b => (k b).mono fun _ e i =>
    congrArg (fun x : OrderedEnds A => x.field) (e i)⟩

lemma draw {u : ℝ → OrderedEnds p.boundary} (h : plot u) (k : Still u)
    (l : (u (-1)).field = p.s) (r : (u 1).field = q.s) :
    ∃ X : BasedTangle p q, BoundaryConnector X ∧ X.field = liftField (fun t => (u t).field) := by
  have v := liftField.via h.regularFamily (fun t => (u t).edge)
  have e := (liftField.slice h.regularFamily 1).trans r
  refine ⟨⟨⟨_, lift_tangleFamily (u := fun z => u z.2) (h.comp contDiff_snd)
    (fun b => (k b).mono fun _ f _ => f), (v _).1, e ▸ q.ends.edge⟩,
    (liftField.slice h.regularFamily _).trans l, e,
    fun _ m => (u _).inDisk ((liftField.mem h.regularFamily).mp m)⟩, ⟨v, ?_⟩, rfl⟩
  intro t
  let s := liftField (fun t => (u t).field)
  change ∀ v ∈ support (restrict s t), Blackboard (restrict s t v)
  rw [show restrict s t = _ from liftField.slice h.regularFamily t]
  exact (u t).hasBlackboardEnds

end OrderedEnds

lemma BoundaryConnector.isotopic (h : BoundaryConnector X) (k : BoundaryConnector Y) :
    Isotopic X Y := by
  let u : ℝ × ℝ → OrderedEnds p.boundary := fun z => (h.step z.2).blend (k.step z.2) z.1
  have d : OrderedEnds.plot u :=
    OrderedEnds.plot.blend (h.steps.comp contDiff_snd) (k.steps.comp contDiff_snd) contDiff_fst
  have g : Pause u := by
    intro b
    filter_upwards [h.pauses b, k.pauses b] with t a c i
    change (h.step t).blend (k.step t) i = _
    rw [a, c]
  have L (i) : (u (i, -1)).field = p.s := by
    have a : k.step (-1) = h.step (-1) := OrderedEnds.ext (Y.lhs.trans X.lhs.symm)
    simp only [u, a, OrderedEnds.blend_self]
    exact X.lhs
  have R (i) : (u (i, 1)).field = q.s := by
    have a : k.step 1 = h.step 1 := OrderedEnds.ext (Y.rhs.trans X.rhs.symm)
    simp only [u, a, OrderedEnds.blend_self]
    exact X.rhs
  have P (i) : OrderedEnds.plot (fun t => u (i, t)) := d.comp (contDiff_const.prodMk contDiff_id)
  choose Z hZ he using fun i =>
    OrderedEnds.draw (p := p) (q := q) (P i) (fun b => (g b).mono fun _ e => e i) (L i) (R i)
  have D : BasedTangle.curve Z := by
    unfold BasedTangle.curve
    rw [funext he]
    exact OrderedEnds.lift_tangleFamily d g
  have S (i t) : restrict (Z i).field t = (u (i, t)).field := by
    rw [he]; exact liftField.slice (P i).regularFamily _

  have x : Z (-1) = X :=
    BasedTangle.ext ((hZ _).transverseSlices.unique h.transverseSlices (Z _).regularFamily X.regularFamily fun t => by
      rw [S]; simp only [u, OrderedEnds.blend_left]; rfl)
  have y : Z 1 = Y :=
    BasedTangle.ext ((hZ _).transverseSlices.unique k.transverseSlices (Z _).regularFamily Y.regularFamily fun t => by
      rw [S]; simp only [u, OrderedEnds.blend_right]; rfl)
  simpa only [x, y] using Isotopic.curve D (-1) 1

private lemma connector_exists (e : p.row = q.row) : ∃ X : BasedTangle p q, BoundaryConnector X ∧
    X.field = liftField (fun t =>
      ((p.orderedEnds rfl).blend (q.orderedEnds (Boundary.row_eq.mp e).symm) t).field) := by
  let x := p.orderedEnds rfl
  let y := q.orderedEnds (Boundary.row_eq.mp e).symm
  have d : OrderedEnds.plot (x.blend y) :=
    OrderedEnds.plot.blend (u := fun _ => x) (v := fun _ => y)
      x.plot_const y.plot_const contDiff_id
  exact OrderedEnds.draw d (fun b => (OrderedEnds.blend_orderedSlices b).mono fun _ h => h x y)
    (by rw [OrderedEnds.blend_left]; rfl) (by rw [OrderedEnds.blend_right]; rfl)

def connector (e : p.row = q.row) := (connector_exists e).choose

lemma connector_good (e : p.row = q.row) : BoundaryConnector (connector e) :=
  (connector_exists e).choose_spec.1

lemma connector_eq (e : p.row = q.row) (f : p.boundary = A) (g : q.boundary = A) :
    (connector e).field = liftField (fun t => ((p.orderedEnds f).blend
          (q.orderedEnds g) t).field) := by
  subst A; exact (connector_exists e).choose_spec.2

lemma connector_self (p : Boundary) : connector (p := p) (q := p) rfl = p.strand := by
  apply BasedTangle.ext
  rw [connector_eq rfl rfl rfl]
  simp only [OrderedEnds.blend_self]
  exact p.ends.lift_const

lemma curve_connector [CompleteSpace J] {p q : J → Boundary}
    (h : Boundary.plot p) (k : Boundary.plot q)
    (e : ∀ i, (p i).row = (q i).row) (f : ∀ i, (p i).boundary = A) :
    BasedTangle.curve (fun i => connector (e i)) := by
  let x (i) := (p i).orderedEnds (f i)
  let y (i) := (q i).orderedEnds ((Boundary.row_eq.mp (e i)).symm.trans (f i))
  let u (z : J × ℝ) := (x z.1).blend (y z.1) z.2
  have g (i) : (connector (e i)).field = liftField (fun t => (u (i, t)).field) :=
    connector_eq (e i) (f i) ((Boundary.row_eq.mp (e i)).symm.trans (f i))
  unfold BasedTangle.curve
  rw [funext g]
  have d : OrderedEnds.plot u :=
    OrderedEnds.plot.blend (u := x ∘ Prod.fst) (v := y ∘ Prod.fst)
      (h.comp contDiff_fst) (k.comp contDiff_fst) contDiff_snd
  exact OrderedEnds.lift_tangleFamily d fun b => (OrderedEnds.blend_orderedSlices b).mono fun _ l
    i => l _ _

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

variable {J K E F : Type}
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A B C : OrientedBoundary}

variable {p q r : Boundary} {X Y Z : BasedTangle p q}

namespace BasedTangle

lemma fit_one (X : BasedTangle p q) : X.fit .one = X :=
  BasedTangle.ext (Scale.one_send _)

lemma place_one (X : BasedTangle p q) : (X.place .one).field = X.field :=
  congrArg Tangle.field (X.toTangle.place_one)

lemma place_place (X : BasedTangle p q) (a b : DiskPlacement) :
    ((X.place a).place b).field = (X.place (b.comp a)).field :=
  congrArg Tangle.field (X.toTangle.place_place b.toPlanarRescaling a.toPlanarRescaling)

lemma stack_strand (X : BasedTangle p q) (a : AdjacentIntervals) :
    X.stack q.strand a = X.fit a.left :=
  BasedTangle.ext (by
    change a.join _ (productRegion q.ends.field) = _
    rw [← X.rhs]
    exact a.join_productRegion_r _)

lemma strand_stack (X : BasedTangle p q) (a : AdjacentIntervals) :
    p.strand.stack X a = X.fit a.right :=
  BasedTangle.ext (a.join_productRegion_l ..)

lemma stack_assoc {s : Boundary} {a b c d : AdjacentIntervals}
    (e : AdjacentIntervals.Aligned a b c d)
    (X : BasedTangle p q) (U : BasedTangle q r) (V : BasedTangle r s) :
    (X.stack U a).stack V b = X.stack (U.stack V d) c :=
  BasedTangle.ext (e.eq (tangle_mate _ _ (X.meets U)) _)

lemma empty_join (X : BasedTangle p q) (a : OrderedPlacements) :
    (Boundary.empty.strand.join X a).field = (X.place a.high).field :=
  zero_add _

lemma join_empty (X : BasedTangle p q) (a : OrderedPlacements) :
    (X.join Boundary.empty.strand a).field = (X.place a.low).field :=
  add_zero _

lemma join_assoc {s u v : Boundary} {a b c d : OrderedPlacements}
    (e : OrderedPlacements.Aligned a b c d)
    (X : BasedTangle p q) (U : BasedTangle r s) (V : BasedTangle u v) :
    ((X.join U a).join V b).field = (X.join (U.join V d) c).field := by
  change ((X.place a.low).place b.low).field + ((U.place a.high).place b.low).field +
    (V.place b.high).field =
    (X.place c.low).field + (((U.place d.low).place c.high).field + ((V.place d.high).place c.high).field)
  simp only [place_place]
  rw [e.first,e.middle,e.last,add_assoc]

lemma grid {s u v : Boundary} (X : BasedTangle p q) (U : BasedTangle q r) (V : BasedTangle s u)
    (W : BasedTangle u v)
    (a : AdjacentIntervals) (b : OrderedPlacements) :
    (X.join V b).stack (U.join W b) a = (X.stack U a).join (V.stack W a) b :=
  BasedTangle.ext (a.join_add (X.place b.low).field (U.place b.low).field
    (V.place b.high).field (W.place b.high).field)

end BasedTangle

open PlanarQuotient

def boundaryFrame : BoundarySystem where
  Boundary := Boundary
  Juxtaposition := OrderedPlacements
  signs := Boundary.row
  onto := Boundary.row_onto
  cat a p q := Boundary.join p q a
  rows a p q := Boundary.row_join p q a
  any := .mid

def basedOperations : DiagramOperations where
  toBoundarySystem := boundaryFrame
  Diagram := BasedTangle
  Rel := Isotopic
  Elementary _ := True
  identityOfEq := connector
  stack X U := BasedTangle.stack X U .mid
  beside a _ _ _ _ X U := BasedTangle.join X U a

namespace BasedTangle

abbrev Matches {s : Boundary} (X : BasedTangle p q) (U : BasedTangle r s) :=
  basedOperations.Compares X U

lemma Matches.congr {s p' q' r' s' : Boundary}
    {U : BasedTangle r s} {X' : BasedTangle p' q'} {U' : BasedTangle r' s'}
    (h : Matches X U) (e : X.field = X'.field) (f : U.field = U'.field) :
    Matches X' U' := by
  cases identityMapL e; cases identityMapR e; cases BasedTangle.ext e
  cases identityMapL f; cases identityMapR f; cases BasedTangle.ext f
  exact h

lemma matches_of {s : Boundary} {U : BasedTangle r s} (e : X.field = U.field) : Matches X U :=
  Matches.congr (X := X) ⟨p, q, rfl, rfl, rfl, rfl, Isotopic.refl _⟩ rfl e

def atFeet {s : Boundary} (X : BasedTangle p q) (e : p.row = r.row) (f : q.row = s.row) :
    BasedTangle r s :=
  (connector e.symm).stack (X.stack (connector f) .mid) .mid

lemma curve.atFeet [CompleteSpace J] {s : Boundary} {p q : J → Boundary}
    {x : ∀ i, BasedTangle (p i) (q i)}
    (h : curve x) (e : ∀ i, (p i).row = r.row) (f : ∀ i, (q i).row = s.row) :
    curve (fun i => (x i).atFeet (e i) (f i)) :=

  (curve_connector (p := fun _ => r) r.ends.plot_const h.lhs
    (fun i => (e i).symm) (fun _ => rfl)).stack
    (h.stack (curve_connector (q := fun _ => s) h.rhs s.ends.plot_const f
      (fun i => Boundary.row_eq.mp (f i))) (AdjacentIntervals.plot_const _))
    (AdjacentIntervals.plot_const _)

lemma curveMatches [CompleteSpace J] {p q : J → Boundary} {x : ∀ i, BasedTangle (p i) (q i)}
    (h : curve x) (a b : J)
    (e : ∀ i, (p i).row = (p a).row) (f : ∀ i, (q i).row = (q a).row) :
    Matches (x a) (x b) :=
  ⟨p a, q a, e a, f a, e b, f b, Isotopic.curve (h.atFeet e f) a b⟩

lemma placeRow (p : Boundary) (a : DiskPlacement) : (p.place a).row = p.row := rfl

lemma placeMatches (X : BasedTangle p q) (a : DiskPlacement) : Matches (X.place a) X := by
  have h := curveMatches (X.curve_const.place (a.blend_plot .one))
    (-1) 1 (fun _ => (placeRow _ _).trans (placeRow _ _).symm)
    (fun _ => (placeRow _ _).trans (placeRow _ _).symm)
  rw [DiskPlacement.blend_left, DiskPlacement.blend_right] at h
  exact h.congr rfl X.place_one

lemma joinMatches {s : Boundary} (X : BasedTangle p q) (U : BasedTangle r s)
    (a b : OrderedPlacements) :
    Matches (X.join U a) (X.join U b) := by
  have h := curveMatches (X.curve_const.join U.curve_const (a.blend_plot b))
    (-1) 1 (fun _ => (Boundary.row_join ..).trans (Boundary.row_join ..).symm)
    (fun _ => (Boundary.row_join ..).trans (Boundary.row_join ..).symm)
  rw [OrderedPlacements.blend_left, OrderedPlacements.blend_right] at h; exact h

end BasedTangle

namespace Isotopic

lemma fit (X : BasedTangle p q) (a : Subinterval) : Isotopic (X.fit a) X := by
  simpa only [Subinterval.blend_left, Subinterval.blend_right, BasedTangle.fit_one]
    using curve (X.curve_const.fit (a.blend_plot .one)) (-1) 1

lemma adjacentIntervals (X : BasedTangle p q) (U : BasedTangle q r) (a b : AdjacentIntervals) :
    Isotopic (X.stack U a) (X.stack U b) := by
  simpa only [AdjacentIntervals.blend_left, AdjacentIntervals.blend_right]
    using curve (X.curve_const.stack U.curve_const (a.blend_plot b)) (-1) 1

lemma assoc {s : Boundary} (X : BasedTangle p q) (U : BasedTangle q r) (V : BasedTangle r s) :
    Isotopic ((X.stack U .mid).stack V .mid) (X.stack (U.stack V .mid) .mid) :=
  (adjacentIntervals _ _ _ .later).trans
    ((of_eq (BasedTangle.stack_assoc AdjacentIntervals.thirds X U V)).trans
        (adjacentIntervals _ _ _ _))

end Isotopic

private lemma vacant :
    connector (p := Boundary.empty) (q := Boundary.empty) rfl = Boundary.empty.strand :=
  connector_self _

def placementModel : DiagramSystem where
  toDiagramOperations := basedOperations
  equiv _ _ := ⟨Isotopic.refl, Isotopic.symm, Isotopic.trans⟩
  elementary_identityOfEq _ := trivial
  elementary_stack _ _ := trivial
  elementary_beside _ _ _ _ _ _ _ _ _ := trivial
  rel_stack h k := Isotopic.stack h k .mid
  rel_beside a _ _ _ _ _ _ _ _ h k := Isotopic.join h k a
  stack_identityOfEq e f := BoundaryConnector.isotopic ((connector_good e).stack (connector_good f) .mid) (connector_good (e.trans f))
  identityOfEq_stack X := by
    change Isotopic (BasedTangle.stack (connector rfl) X .mid) X
    erw [connector_self, BasedTangle.strand_stack]; exact Isotopic.fit _ _
  stack_identityOfEq_end X := by
    change Isotopic (BasedTangle.stack X (connector rfl) .mid) X
    erw [connector_self, BasedTangle.stack_strand]; exact Isotopic.fit _ _
  stack_assoc := Isotopic.assoc
  beside_identityOfEq a p q r s e f := BoundaryConnector.isotopic ((connector_good e).join (connector_good f) a) (connector_good
    ((basedOperations.rows a p r).trans ((congrArg₂ (·++·) e f).trans (basedOperations.rows a q s).symm)))
  interchange b _ _ _ _ _ _ X V U W _ := Isotopic.of_eq (BasedTangle.grid X U V W .mid b)
  beside_juxtaposition a b _ _ _ _ X U := BasedTangle.joinMatches X U a b

  beside_left X := by
    let b := OrderedPlacements.mid
    refine ⟨Boundary.empty, b, rfl, ?_⟩
    change BasedTangle.Matches (BasedTangle.join (connector (p := Boundary.empty)
          (q := Boundary.empty) rfl) X b) X
    rw [vacant]
    exact (BasedTangle.placeMatches X b.high).congr (BasedTangle.empty_join X b).symm rfl
  beside_right X := by
    let b := OrderedPlacements.mid
    refine ⟨Boundary.empty, b, rfl, ?_⟩
    change BasedTangle.Matches (BasedTangle.join X (connector (p := Boundary.empty)
          (q := Boundary.empty) rfl) b) X
    rw [vacant]
    exact (BasedTangle.placeMatches X b.low).congr (BasedTangle.join_empty X b).symm rfl
  beside_assoc X U V := ⟨AdjacentIntervals.later.orderedPlacements, OrderedPlacements.mid, AdjacentIntervals.earlier.orderedPlacements, OrderedPlacements.mid,
    BasedTangle.matches_of (BasedTangle.join_assoc OrderedPlacements.thirds X U V)⟩

namespace BasedTangle

abbrev isotopyClass (X : BasedTangle p q) : placementModel.Class := placementModel.mkClass X

lemma isotopyClass_eq : X.isotopyClass = Y.isotopyClass ↔ Isotopic X Y := placementModel.mkClass_eq

lemma isotopyClass_stack (X : BasedTangle p q) (U : BasedTangle q r) (a : AdjacentIntervals) :
    (X.stack U a).isotopyClass = X.isotopyClass.comp U.isotopyClass :=
  (isotopyClass_eq.mpr (Isotopic.adjacentIntervals X U a .mid)).trans
    (placementModel.mkClass_stack X U)

lemma isotopyClass_join {s : Boundary} (X : BasedTangle p q) (U : BasedTangle r s)
    (a : OrderedPlacements) :
    (X.join U a).isotopyClass = X.isotopyClass.tensor U.isotopyClass :=
  placementModel.mkClass_beside a X U

lemma isotopyClass_connector (e : p.row = q.row) :
    (connector e).isotopyClass = placementModel.id p.row :=
  placementModel.mkClass_identityOfEq e

lemma isotopyClass_pass (X : BasedTangle p q) : X.isotopyClass.HasElementaryRep :=
  placementModel.hasElementaryRep (show placementModel.Elementary X from trivial)

end BasedTangle

lemma all_pass (c : placementModel.Class) : c.HasElementaryRep := by
  obtain ⟨_, _, X, rfl⟩ := placementModel.realize c
  exact BasedTangle.isotopyClass_pass X

end

end OAI.Geometry.Skein.SignedDisk.MovieMap
