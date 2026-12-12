import OAI.Geometry.Skein.CupCap.CollaredFlows
import OAI.Geometry.Skein.CylinderReflection

/-!
Reflected profiles and a subdivision into quarters describe the placement of one cup inside another.
-/

namespace OAI.Geometry.Skein.CupCap

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open scoped ContDiff

open LittleDisks CylinderReparam

variable {h : PhaseMode} {K : BallOperations} {Y : Manifold.Collars.OrientedManifold 2}
variable {e : Cylinder.Boundary h Y} {a : DecoratedTangle e.signature} {s : SmoothCutoff}
  {g : OrderedPair}

lemma Covers.mirror {a : DecoratedTangle e.signature} (ha : Covers s a.flat) :
    Covers s a.mirror.flat := by
  obtain ⟨d, hd, p, f⟩ := ha
  rw [extendedDecoration_mirror]
  exact ⟨d, hd, p.mirror, f⟩

lemma mirror_pullProfile {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (a : DecoratedTangle e.signature) :
    pullProfile a.flat (-p) = pullProfile a.mirror.flat p := by
  rw [extendedDecoration_mirror]
  exact funext fun _ =>
    (pullParam_pullParam a.flat.field (smooth_line hp)
      (smooth_line (contDiff_id.neg))).symm

lemma Covers.pullProfile_neg (ha : Covers s a.flat) :
    pullProfile a.flat (-s.f) = a.mirror.flat.field := by
  rw [mirror_pullProfile s.smooth, ha.mirror.pullProfile_eq]

lemma FlowMovie.positiveCount (ha : Covers s a.flat) :
    FlowMovie a (Ioo (-1) 1) (s.f ∘ Prod.fst) (-1) 1 a a :=
  ⟨rfl, flat_activeRegion _, s.constantOnTail.flow, s.constantOnTail.flanks, ha.pullProfile_eq,
      ha.pullProfile_eq⟩

lemma FlowMovie.minus (ha : Covers s a.flat) :
    FlowMovie a (Ioo (-1) 1) ((-s.f) ∘ Prod.fst) 1 (-1) a.mirror a.mirror :=
  ⟨e.same.symm, flat_activeRegion _, s.constantOnTail_neg.flow, s.constantOnTail_neg.flanks,
      ha.pullProfile_neg, ha.pullProfile_neg⟩

variable [IntervalOperations]

abbrev cupTarget (a : DecoratedTangle e.signature) (g : OrderedPair) :
    DecoratedTangle (Boundary.unit e.src).signature :=
  CylinderReparam.concat a a.mirror rfl g

abbrev capSource (a : DecoratedTangle e.signature) (g : OrderedPair) :
    DecoratedTangle (Boundary.unit e.tgt).signature :=
  CylinderReparam.concat a.mirror a rfl g

lemma FlowMovie.cup (ha : Covers s a.flat) (g : OrderedPair) :
    FlowMovie a (Ioo (-1) 1) (s.cupFlow g) (-1) (-1) (constantDecoration e.src)
      (cupTarget a g) := by
  refine ⟨rfl, flat_activeRegion _, s.cupFlow_regular g, (s.cupFlow_collaredFlow g).flanks, ?_, ?_⟩
  · change pullProfile _ (timeSlice (s.cupFlow g) _) = _
    rw [s.cupFlow_start, west_pullProfile, constantDecoration_flat]
    rfl
  · change pullProfile _ (timeSlice (s.cupFlow g) _) = _
    rw [s.cupFlow_finish]
    exact ((FlowMovie.positiveCount ha).joinFlows (minus ha) rfl g).finish

lemma FlowMovie.cap (ha : Covers s a.flat) (g : OrderedPair) :
    FlowMovie a (Ioo (-1) 1) (s.capFlow g) 1 1 (capSource a g) (constantDecoration e.tgt) := by
  refine ⟨e.same.symm, flat_activeRegion _, s.capFlow_regular g, (s.capFlow_collaredFlow g).flanks,
      ?_, ?_⟩
  · change pullProfile _ (timeSlice (s.capFlow g) _) = _
    rw [s.capFlow_start]
    exact ((minus ha).joinFlows (FlowMovie.positiveCount ha) rfl g).start
  · change pullProfile _ (timeSlice (s.capFlow g) _) = _
    rw [s.capFlow_finish, east_pullProfile, constantDecoration_flat]
    rfl

def cupSmoothCutoff (K : BallOperations) (a : DecoratedTangle e.signature) (g : OrderedPair)
    {s : SmoothCutoff}
    (ha : Covers s a.flat) : Movie K (constantDecoration e.src) (cupTarget a g) :=
  (FlowMovie.cup ha g).movie K

def capSmoothCutoff (K : BallOperations) (a : DecoratedTangle e.signature) (g : OrderedPair)
    {s : SmoothCutoff}
    (ha : Covers s a.flat) : Movie K (capSource a g) (constantDecoration e.tgt) :=
  (FlowMovie.cap ha g).movie K

lemma cupSmoothCutoff_field (ha : Covers s a.flat) :
    (cupSmoothCutoff K a g ha).val.field = restrictDomain (pullFlow a.flat (s.cupFlow g)) := rfl

def cupMovie (K : BallOperations) (a : DecoratedTangle e.signature) (g : OrderedPair) :
    Movie K (constantDecoration e.src) (cupTarget a g) :=
  cupSmoothCutoff K a g (covers_some a.flat).choose_spec

def capMovie (K : BallOperations) (a : DecoratedTangle e.signature) (g : OrderedPair) :
    Movie K (capSource a g) (constantDecoration e.tgt) :=
  capSmoothCutoff K a g (covers_some a.flat).choose_spec

section Wide

variable {k : ℕ} {P : OpenManifold k} {t : Set P.X}
  {e : P.X → Cylinder.Boundary h Y} {a : ∀ p, DecoratedTangle (e p).signature}
    {g : P.X → OrderedPair} {s : P.X → SmoothCutoff}

lemma FlowMovieFamily.cup (ht : IsCompact t) (ha : DecoratedTangleFamilyOn P t a)
    (hg : OrderedPair.Family P t g) (hs : SmoothCutoff.Family P t s)
    (h : ∀ p ∈ t, Covers (s p) (a p).flat) :
    FlowMovieFamily P t a (Ioo (-1) 1) (fun p => (s p).cupFlow (g p)) (-1) (-1)
      (fun p => constantDecoration (e p).src) (fun p => cupTarget (a p) (g p)) :=
  let ⟨_, hc, c⟩ := hs.collars g
  let ⟨_, hf, f⟩ := hs.flanks hg ht
  ⟨ha, fun p hp => .cup (h p hp) _, (hs.smoothly hg).1,
    ⟨_, hc, fun p hp => (c p hp).1⟩, ⟨_, hf, fun p hp => (f p hp).1⟩⟩

lemma FlowMovieFamily.cap (ht : IsCompact t) (ha : DecoratedTangleFamilyOn P t a)
    (hg : OrderedPair.Family P t g) (hs : SmoothCutoff.Family P t s)
    (h : ∀ p ∈ t, Covers (s p) (a p).flat) :
    FlowMovieFamily P t a (Ioo (-1) 1) (fun p => (s p).capFlow (g p)) 1 1
      (fun p => capSource (a p) (g p)) (fun p => constantDecoration (e p).tgt) :=
  let ⟨_, hc, c⟩ := hs.collars g
  let ⟨_, hf, f⟩ := hs.flanks hg ht
  ⟨ha, fun p hp => .cap (h p hp) _, (hs.smoothly hg).2,
    ⟨_, hc, fun p hp => (c p hp).2⟩, ⟨_, hf, fun p hp => (f p hp).2⟩⟩

variable [T2Space P.X]

lemma cupSmoothCutoff_rolling (ht : IsCompact t) (ha : DecoratedTangleFamilyOn P t a)
    (hg : OrderedPair.Family P t g) (hs : SmoothCutoff.Family P t s)
    (h : ∀ p, Covers (s p) (a p).flat) :
    PictureFamily P t (fun p => cupSmoothCutoff K (a p) (g p) (h p)) :=
  (FlowMovieFamily.cup ht ha hg hs (fun p _ => h p)).rolling
    (fun p => .cup (h p) _) (constantDecoration_family (ha.flat.boundary.src))
    (concat_family ht ha ha.mirror (fun _ => rfl) hg) K

lemma capSmoothCutoff_rolling (ht : IsCompact t) (ha : DecoratedTangleFamilyOn P t a)
    (hg : OrderedPair.Family P t g) (hs : SmoothCutoff.Family P t s)
    (h : ∀ p, Covers (s p) (a p).flat) :
    PictureFamily P t (fun p => capSmoothCutoff K (a p) (g p) (h p)) :=
  (FlowMovieFamily.cap ht ha hg hs (fun p _ => h p)).rolling
    (fun p => .cap (h p) _) (concat_family ht ha.mirror ha (fun _ => rfl) hg)
    (constantDecoration_family (ha.flat.boundary.tgt)) K

end Wide

abbrev MovieIsotopy {M : Manifold.Collars.CollaredPiece 2} {b : Background h M}
    {x y : DecoratedTangle b}
    (a c : Movie K x y) :=
  Motion h (ambientWeight b) a.val c.val

lemma cupSmoothCutoff_independent {t : SmoothCutoff} (hs : Covers s a.flat) (ht : Covers t a.flat) :
    MovieIsotopy (cupSmoothCutoff K a g hs) (cupSmoothCutoff K a g ht) := by
  have hm := (FlowMovieFamily.cup
    (show IsCompact unitIntervalSet from isCompact_Icc)
    (.const a) (.const g) (SmoothCutoff.blend_family s t) (fun r _ => hs.blend ht r)).motion K
  rw [SmoothCutoff.blend_zero, SmoothCutoff.blend_one] at hm
  exact hm

lemma capSmoothCutoff_independent {t : SmoothCutoff} (hs : Covers s a.flat) (ht : Covers t a.flat) :
    MovieIsotopy (capSmoothCutoff K a g hs) (capSmoothCutoff K a g ht) := by
  have hm := (FlowMovieFamily.cap
    (show IsCompact unitIntervalSet from isCompact_Icc)
    (.const a) (.const g) (SmoothCutoff.blend_family s t) (fun r _ => hs.blend ht r)).motion K
  rw [SmoothCutoff.blend_zero, SmoothCutoff.blend_one] at hm
  exact hm

lemma cupSmoothCutoff_motion (hs : Covers s a.flat) :
    MovieIsotopy (cupSmoothCutoff K a g hs) (cupMovie K a g) :=
  cupSmoothCutoff_independent hs _

lemma capSmoothCutoff_motion (hs : Covers s a.flat) :
    MovieIsotopy (capSmoothCutoff K a g hs) (capMovie K a g) :=
  capSmoothCutoff_independent hs _

def castEndpoints {M : Manifold.Collars.CollaredPiece 2} {b : Background h M}
    {x y x' y' : DecoratedTangle b}
    (a : Movie K x y) (ex : x = x') (ey : y = y') :
    Movie K x' y' :=
  ⟨a.val, by subst x'; subst y'; exact a.property⟩

section Through

variable (d : PhasedTangle.Boundary h Y.toOpenManifold)

omit [IntervalOperations] in
lemma mirror_constantDecoration :
    (constantDecoration d).mirror = constantDecoration d := by
  rw [constantDecoration, mirror_act, ExtendedDecoration.mirror_through]

lemma constantDecoration_target (g : OrderedPair) :
    cupTarget (constantDecoration d) g = constantDecoration d := by
  rw [cupTarget, mirror_constantDecoration]
  exact (constantDecoration_concat (constantDecoration d) g).trans (rescale_constantDecoration _ _)

omit [IntervalOperations] in
lemma constantDecoration_pullFlow {b : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ b) :
    restrictDomain (pullFlow (constantDecoration d).flat b) = still (constantDecoration d) := by
  rw [← restrictDomain_pullParam]
  refine congrArg restrictDomain (funext fun _ => ?_)
  rw [constantDecoration_flat]
  exact (pullParam_constantParam d.field (smooth_pair h)).trans
    (pullParam_constantParam d.field smooth_x).symm

variable [HasMovieOperations]

lemma cup_constantDecoration (g : OrderedPair) :
    castEndpoints (cupMovie K (constantDecoration d) g) rfl (constantDecoration_target d g) =
      idle K (constantDecoration d) :=
  Subtype.ext (GermDiagram.ext (constantDecoration_pullFlow d
        (SmoothCutoff.cupFlow_regular _ _).smooth) rfl)

end Through

/-- Positive count on a foot configuration. -/
def positiveCount (p : Configuration Y) : ℤ :=
  (p.sites.filter (positiveAt p ·)).card

/-- Unit quantum degree. -/
def degreeShift (e : Cylinder.Boundary h Y) : ℤ :=
  CupCap.positiveCount e.s - CupCap.positiveCount e.t

omit [IntervalOperations] in
lemma degreeShift_rev (e : Cylinder.Boundary h Y) : degreeShift e.rev = -degreeShift e := by
  rw [degreeShift, degreeShift, neg_sub]; rfl

omit [IntervalOperations] in
lemma degreeShift_seq (e d : Cylinder.Boundary h Y) (ed : e.tgt = d.src) :
    degreeShift (e.seq d ed) = degreeShift e + degreeShift d := by
  change CupCap.positiveCount e.s - CupCap.positiveCount d.t = CupCap.positiveCount e.s -
    CupCap.positiveCount e.t + (CupCap.positiveCount d.s - CupCap.positiveCount d.t)
  have ht : e.t = d.s := congrArg Boundary.points ed
  rw [ht]; ring

structure DegreeLaw : Prop where
  cup {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y} (K : BallOperations) (a : DecoratedTangle e.signature) (g : OrderedPair) :
    CylinderMovie.degree (cupMovie K a g) = (0, degreeShift e)
  cap {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y} (K : BallOperations) (a : DecoratedTangle e.signature) (g : OrderedPair) :
    CylinderMovie.degree (capMovie K a g) = (0, -degreeShift e)

/-- Matching the two sets of spacing parameters for triple assembly. -/
structure Align (i j k l : OrderedPair) : Prop where
  left : j.l * i.l = k.l
  middle : j.l * i.r = k.r * l.l
  right : j.r = k.r * l.r

omit [IntervalOperations] in
lemma Align.thirds : Align .half .late .early .half :=
  ⟨OrderedPair.alignL, OrderedPair.alignM, OrderedPair.alignR⟩

variable [HasMovieOperations]

abbrev zig (K : BallOperations) (a : DecoratedTangle e.signature) {i j k l : OrderedPair}
    (m : Align i j k l) :
    Movie K (rescale a j.r) (rescale a k.l) :=
  splice
    (castEndpoints (concatPathClass (idle K a) (capMovie K a l) rfl k)
      rfl (concat_constantDecoration a k))
    (castEndpoints (concatPathClass (cupMovie K a i) (idle K a) rfl j)
      (constantDecoration_concat a j)
      (align m.left m.middle m.right a a.mirror a rfl rfl))

abbrev zag (K : BallOperations) (a : DecoratedTangle e.signature) {i j k l : OrderedPair}
    (m : Align i j k l) :
    Movie K (rescale a.mirror k.l) (rescale a.mirror j.r) :=
  splice
    (castEndpoints (concatPathClass (capMovie K a i) (idle K a.mirror) rfl j)
      (align m.left m.middle m.right a.mirror a a.mirror rfl rfl)
      (constantDecoration_concat a.mirror j))
    (castEndpoints (concatPathClass (idle K a.mirror) (cupMovie K a l) rfl k)
      (concat_constantDecoration a.mirror k) rfl)

structure SnakeIsotopies : Prop where
  zig_rescale {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y} (K : BallOperations) (a : DecoratedTangle e.signature)
      {i j k l : OrderedPair} (m : Align i j k l) :
    MovieIsotopy (zig K a m) ((rescalePath a j.r k.l).trace K)
  zag_rescale {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y} (K : BallOperations) (a : DecoratedTangle e.signature)
      {i j k l : OrderedPair} (m : Align i j k l) :
    MovieIsotopy (zag K a m) ((rescalePath a.mirror k.l j.r).trace K)

end

end OAI.Geometry.Skein.CupCap

namespace OAI.Geometry.Skein.CupCap

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open LittleDisks CylinderReparam

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {e d : Cylinder.Boundary h Y}

def reflection : Field (infiniteCylinder Y) →+ Field (infiniteCylinder Y) :=
  pull (infiniteCylinder Y) (flipInfiniteCylinder Y)

lemma reflect_pushMark (g : Interval) (p : Field (infiniteCylinder Y)) :
    CupCap.reflection (g.pushMark p) = Interval.pushMark (flipLittleDisk g)
      (CupCap.reflection p) := by
  have hs (g : Interval) (z) :
      SmoothAt (infiniteCylinder Y) (infiniteCylinder Y) (Prod.map id g.toHomothety⁻¹.f) z :=
    smoothAt_prodMap_id (smooth_line (scale_smooth _))
  have hn := fun z => (flipInfiniteCylinder_here (Y := Y) z).smoothAt
  rw [Interval.pushMark_def, Interval.pushMark_def, CupCap.reflection,
    pull_comp hn (hs _), pull_comp (hs _) hn]
  congr 2
  funext z
  refine Prod.ext rfl ?_
  change g.toHomothety⁻¹.f (-z.2) = - (flipScale _)⁻¹.f z.2
  rw [flipScale_inv_f, neg_neg]

lemma reflection_base (p : Field Y.toOpenManifold) :
    CupCap.reflection (pull (infiniteCylinder Y) Prod.fst p) =
      pull (infiniteCylinder Y) Prod.fst p :=
  pull_comp (fun _ => (flipInfiniteCylinder_here _).smoothAt) (fun _ => smoothAt_fst) p

lemma flat_reflection (x : DecoratedTangle e.signature) :
    x.mirror.flat.field = CupCap.reflection x.flat.field := by
  rw [extendedDecoration_mirror]
  exact gaugePull_one ..

lemma act_eq {x y : DecoratedTangle e.signature} (h : x.flat.field = y.flat.field) : x = y :=
  defect_inj (by rw [defect, defect, h])

section
variable [IntervalOperations]

lemma mirror_rescale (x : DecoratedTangle e.signature) (g : Interval) :
    (rescale x g).mirror = rescale x.mirror (flipLittleDisk g) :=
  act_eq (by rw [flat_reflection, rescale_flat, reflect_pushMark, rescale_flat, flat_reflection])

lemma mirror_concat (x : DecoratedTangle e.signature) (y : DecoratedTangle d.signature)
    (ed : e.tgt = d.src) (f : OrderedPair) :
    (CylinderReparam.concat x y ed f).mirror =
      CylinderReparam.concat y.mirror x.mirror ed.symm f.flip := by
  apply act_eq
  change (CylinderReparam.concat x y ed f).mirror.flat.field =
    (CylinderReparam.concat y.mirror x.mirror ed.symm f.flip).flat.field
  rw [flat_reflection, concat_flat, concat_flat, map_sub, map_add,
    reflect_pushMark, reflect_pushMark, reflection_base, flat_reflection, flat_reflection]
  rw [← ed, add_comm]
  rfl

lemma mirror_halves (x : DecoratedTangle e.signature) (y : DecoratedTangle d.signature)
    (ed : e.tgt = d.src) :
    (CylinderReparam.concat x y ed .half).mirror =
      CylinderReparam.concat y.mirror x.mirror ed.symm .half := by
  rw [mirror_concat, OrderedPair.flip_half]

end

def squeeze (g : Interval) (f : OrderedPair) : OrderedPair where
  l := f.l * g
  r := f.r * flipLittleDisk g
  le := by
    rw [Homothety.hi, LittleDisk.mul_f, Homothety.lo, LittleDisk.mul_f]
    exact (f.l.mono.monotone g.hi_le_one).trans (f.le.trans (f.r.mono.monotone
          (flipLittleDisk g).neg_one_le_lo))

lemma squeeze_one (f : OrderedPair) : squeeze 1 f = f :=
  OrderedPair.ext (mul_one _) (by change f.r * flipLittleDisk 1 = _; rw [flipLittleDisk_one, mul_one])

lemma cup_rescale [IntervalOperations] (x : DecoratedTangle e.signature) (g : Interval)
    (f : OrderedPair) :
    cupTarget (rescale x g) f = cupTarget x (squeeze g f) := by
  unfold cupTarget
  rw [mirror_rescale]
  apply defect_inj
  rw [concat_defect, rescale_defect, rescale_defect, ← Interval.pushMark_mul,
      ← Interval.pushMark_mul, concat_defect]
  rfl

def outer := squeeze OrderedPair.half.l .half

def thick : OrderedPair where
  l := ⟨⟨-(1/4), 3/4, by norm_num⟩, by change ‖-(1/4 : ℝ)‖+3/4 ≤ _; norm_num⟩
  r := outer.r
  le := by
    have h : flipLittleDisk OrderedPair.half.l = OrderedPair.half.r :=
      congrArg OrderedPair.r OrderedPair.flip_half
    rw [Homothety.hi_eq]
    change -(1/4)+3/4 ≤ (OrderedPair.half.r * flipLittleDisk OrderedPair.half.l).lo
    rw [h, Homothety.lo, LittleDisk.mul_f, OrderedPair.half_r, OrderedPair.half_r]
    norm_num

lemma outer_l : outer.l = OrderedPair.half.l * OrderedPair.half.l := rfl

lemma outer_r : outer.r = OrderedPair.half.r * OrderedPair.half.r :=
  congrArg (OrderedPair.half.r * ·) (congrArg OrderedPair.r OrderedPair.flip_half)

lemma quarterAlign : Align .late thick .half .half := by
  refine ⟨Interval.ext_f (fun x => ?_), Interval.ext_f (fun x => ?_), outer_r⟩
  · rw [LittleDisk.mul_f, OrderedPair.half_l]
    change -(1/4)+3/4*(-(1/3)+2/3*x) = _
    ring
  · rw [LittleDisk.mul_f, LittleDisk.mul_f, OrderedPair.half_r, OrderedPair.half_l]
    change -(1/4)+3/4*(2/3+1/3*x) = _
    ring

lemma quarter_first : thick.l * OrderedPair.early.l = outer.l := by
  rw [← OrderedPair.alignL, ← mul_assoc, quarterAlign.left, outer_l]

def middle : Interval := thick.l * OrderedPair.early.r

lemma middle_f (x : ℝ) : middle.f x = x/2 := by
  rw [middle, LittleDisk.mul_f]
  change -(1/4)+3/4*(1/3+2/3*x) = _
  ring

lemma quarter_second : middle * OrderedPair.half.l = OrderedPair.half.l * OrderedPair.half.r := by
  rw [middle, mul_assoc, ← OrderedPair.alignM, ← mul_assoc, quarterAlign.left]

lemma quarter_third : middle * OrderedPair.half.r = OrderedPair.half.r * OrderedPair.half.l := by
  rw [middle, mul_assoc, ← OrderedPair.alignR, quarterAlign.middle]

variable [IntervalOperations]

abbrev enclose (x : DecoratedTangle e.signature) {q : PhasedTangle.Boundary h Y.toOpenManifold}
    (eq : e.tgt = q) :
    Unary (Boundary.unit q).signature (Boundary.unit e.src).signature :=
  nest
    (slotL (joinOp (e := e.seq (.unit q) eq) (d := e.rev) eq.symm thick) x.mirror)
    (slotR (joinOp (e := e) (d := .unit q) eq .early) x)

variable {q : PhasedTangle.Boundary h Y.toOpenManifold}

lemma enclose_place (x : DecoratedTangle e.signature) (eq : e.tgt = q) :
    ((enclose x eq).placements ()).f = Prod.map id middle.bandMap := by
  unfold enclose
  rw [nest_e]
  have p := (joinSpec (e := e.seq (.unit q) eq) (d := e.rev) eq.symm thick).placeL
  have r := (joinSpec (e := e) (d := .unit q) eq .early).placeR
  funext z
  change ((joinOp _ _).placements false).f (((joinOp _ _).placements true).f z) = _
  rw [p, r]
  exact Prod.ext rfl (Subtype.ext (LittleDisk.mul_f ..).symm)

lemma enclose_constantDecoration (x : DecoratedTangle e.signature) (eq : e.tgt = q) :
    applyUnary (enclose x eq) (constantDecoration q) = cupTarget x outer := by
  apply defect_inj
  change defect (CylinderReparam.concat (CylinderReparam.concat x (constantDecoration q) eq .early)
      x.mirror eq.symm thick)
    = defect (CylinderReparam.concat x x.mirror rfl outer)
  rw [concat_defect, concat_defect, concat_defect, constantDecoration_defect, map_zero, add_zero,
    ← Interval.pushMark_mul, quarter_first]
  rfl

lemma enclose_target (x : DecoratedTangle e.signature) (y : DecoratedTangle d.signature)
    (ed : e.tgt = d.src) :
    applyUnary (enclose x ed) (cupTarget y .half) = cupTarget
      (CylinderReparam.concat x y ed .half) .half := by
  unfold cupTarget
  rw [mirror_halves]
  exact (congrArg (fun w => CylinderReparam.concat w x.mirror ed.symm thick)
    (thirds x y y.mirror ed rfl).symm).trans
      (align quarterAlign.left quarterAlign.middle quarterAlign.right
        (CylinderReparam.concat x y ed .half) y.mirror x.mirror rfl ed.symm)

end

end OAI.Geometry.Skein.CupCap
