module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.StubsReturn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Breeze.Spin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Stubs.Lights
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Raster

/-!
# Slides and pairing

Proofs of the comparisons in `Return`. They also serve in the deck
conditions when building a coil.

The invariant is an aligned pair on two chords; it moves on the whole
ruling, and is stable through halos. Thus also a pair with a matched
slope instead of matched affine point. On short segments we have
moreover all the position comparisons and, with a provision for
retapering, all the light comparisons.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Stubs

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc T.Glide DSL

open Rotate
open scoped Matrix
variable [Zoom]

section
variable (c d : Coil) (i : Iso) (t z y : K) (a b : Coord K)

/-- Combined slide, flip and/or taper change. -/
structure Team : Prop where
  left : Shell c
  right : Shell d
  pat : c.toPattern = d.toPattern
  thread : c.toThread = d.toThread
  part : c.Partners d
  motion {u} : u ∈ c.b.pocketBand →
    land d.b d.rev (slide t z u) = i.pos (land c.b c.rev u)

structure Aligned : Prop extends Team c d i t z where
  lc : c.Center y
  la : c.pure y a.1
  step : b = (c.chord y).slide t z a

structure Short : Prop extends Aligned c d i t z y a b where
  length : Price c.fee a.2

end

variable {c d : Coil} {i : Iso} {t z y : K} {a b : Coord K} {p : ℝ} {l : Launch K}

namespace Shell
variable (h : Shell c)
include h

lemma delta_eq (hy : c.Center y) (t z) :
    c.spindle.delta y t z = (c.chord y).shift t z := by
  have py : c.pure y (pivot y) := show Price _ (y - y) by rw [sub_self]; exact .zero
  rw [Spindle.delta]
  rw [(h.labels hy py).azim, (h.labels hy py).tilt]
  rfl

lemma moveLabel (hy : c.Center y) (d : c.pure y l) (t z) :
    c.moveLabel l t z = l + (c.chord y).shift t z := by
  rw [Coil.moveLabel, (h.labels hy d).center, h.delta_eq hy]

lemma move (hy : c.Center y) (d : c.pure y a.1) (t z) :
    c.move a t z = (c.chord y).slide t z a := by
  rw [Coil.move, h.moveLabel hy d]
  rfl

lemma move_add (hl : c.Pure l) (t z u v) :
    c.moveLabel (c.moveLabel l t z) u v = c.moveLabel l (t + u) (z + v) := by
  obtain ⟨y, hy, d⟩ := hl
  rw [h.moveLabel hy d t z, h.moveLabel hy (pure_shift d ..), h.moveLabel hy d,
    add_assoc]
  congr 1
  ext j
  fin_cases j
  · change t + (c.chord y).q * z + (u + (c.chord y).q * v) =
      t + u + (c.chord y).q * (z + v)
    rw [mul_add, add_add_add_comm]
  · exact (mul_add _ _ _).symm
  · exact add_zero _

lemma twin (t z : K) (i : Iso)
    (e : ∀ {u}, u ∈ c.b.pocketBand → land c.b c.rev (slide t z u) = i.pos (land c.b c.rev u)) :
    Team c c i t z :=
  ⟨h, h, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, e⟩

lemma az (t z) : Team c c (c.az t z) t z := by
  apply h.twin
  intro u hu
  dsimp only [Coil.az]
  rw [Iso.pos_az_eq]
  exact land_slide h.regular hu c.rev t z

lemma turn (hz : Turn (z * c.b.pocketUnit / 3)) : Team c c .ident 0 z := by
  apply h.twin
  intro u hu
  rw [Iso.pos_ident]
  exact land_deck h.regular hu c.rev hz

lemma off (ha : ¬ Price c.fee a.2) :
    c.wing.chart.light a = 0 ∧ c.wing.canvas a = 0 := by
  have e := (h.light_range a).1.eq_or_lt.resolve_right (fun g =>
    let ⟨_, _, d⟩ := h.lit.wavy g
    ha d.2)
  exact ⟨e.symm, ((h.canvas_range a).1.eq_or_lt.resolve_right
    (fun g => zero_ne_one (e.trans (h.light_one g)))).symm⟩

end Shell

omit [Zoom] in
lemma more {V : Type} [AddCommGroup V] [Prices V] {v : V} (a : V) (hv : High p v) :
    a + v ∈ disc p a :=
  mem_disc.mpr (by rwa [add_sub_cancel_left])

lemma Team.center (h : Team c d i t z) (y) : c.Center y ↔ d.Center y := by
  unfold Coil.Center
  rw [h.thread]

lemma Team.align (h : Team c d i t z) (hy : c.Center y) (e : c.pure y a.1) :
    Aligned c d i t z y a (c.move a t z) :=
  ⟨h, hy, e, h.left.move hy e ..⟩

lemma Team.forward (h : Team c d i t z) (hy : c.Center y) (e : c.wavy y a) :
    Short c d i t z y a (c.move a t z) :=
  ⟨h.align hy e.1, e.2⟩

lemma Team.backward (h : Team c d i t z) (g : d.Wavy b) :
    ∃ a y, Short c d i t z y a b := by
  obtain ⟨y, hy, w⟩ := g
  rw [← h.pat] at w
  have a := wavy_slide w (c.chord y) (-t) (-z)
  refine ⟨_, y, ⟨h, (h.center y).mpr hy, a.1, ?_⟩, a.2⟩
  simpa only [neg_neg] using (slide_neg (c.chord y) b (-t) (-z)).symm

/-! ## Along a ruling -/

namespace Aligned
variable (h : Aligned c d i t z y a b)
include h

lemma fst : b.1 = a.1 + (c.chord y).shift t z := congrArg Prod.fst h.step
lemma snd : b.2 = a.2 := by rw [h.step]; rfl
lemma rc : d.Center y := (h.center y).mp h.lc

lemma lb : c.pure y b.1 := by
  rw [h.fst]
  exact pure_shift h.la _ _ _

lemma rb : d.pure y b.1 := by rw [← h.pat]; exact h.lb

lemma lp : c.Pure a.1 := ⟨y, h.lc, h.la⟩
lemma rp : d.Pure b.1 := ⟨y, h.rc, h.rb⟩

lemma len : Price c.fee a.2 ↔ Price d.fee b.2 := by rw [h.snd, h.pat]

lemma tick (s) : Aligned c d i t z y (a.1, s) (b.1, s) :=
  ⟨h.toTeam, h.lc, h.la, by rw [h.fst]; rfl⟩

lemma add (hp : 2 * c.fee ≤ p) {u : Coord K} (hu : High p u) :
    Aligned c d i t z y (a + u) (b + u) :=
  ⟨h.toTeam, h.lc, pure_disc h.la (more _ (hu.fst.mono hp)), by
    refine Prod.ext ?_ ?_
    · change b.1 + u.1 = a.1 + u.1 + _
      rw [h.fst, add_right_comm]
    · change b.2 + u.2 = a.2 + u.2
      rw [h.snd]⟩

lemma center_eq : d.spindle.center b.1 = c.spindle.center a.1 :=
  (h.right.labels h.rc h.rb).center.trans (h.left.labels h.lc h.la).center.symm

lemma crest_eq : d.spindle.crest b.1 = c.spindle.crest a.1 := by
  rw [(h.right.labels h.rc h.rb).crest, (h.left.labels h.lc h.la).crest, h.fst,
    ← h.part.chord, crest_shift]

lemma crest : d.crest b.1 = c.crest a.1 := by rw [Coil.crest, Coil.crest, h.crest_eq, h.pat]

lemma shine : d.wing.shine b.1 = c.wing.shine a.1 := by
  rw [h.right.lit.beam h.rp, h.left.lit.beam h.lp, h.crest, h.thread]

lemma offset : d.offset b = c.offset a := by
  rw [Coil.offset, Coil.offset, Coil.switch, Coil.switch, h.crest, h.center_eq, h.snd,
    h.pat, h.thread]

lemma hinge : d.wing.hinge b = c.wing.hinge a := by
  rw [h.right.lit.hinge h.rp, h.left.lit.hinge h.lp, h.offset, h.pat]

lemma slope : d.wing.warp.slope b = c.wing.warp.slope a := by
  rw [← h.part.warp, h.step]
  exact (h.left.coherent h.lc).slope h.la ..

lemma g : d.wing.warp.g b = c.wing.warp.g a := by
  rw [← h.part.warp, h.step]
  exact (h.left.coherent h.lc).g h.la ..

lemma leg : d.wing.leg b = c.wing.leg a := by
  rw [← h.part.leg, h.step]
  exact (h.left.coherent h.lc).leg h.la ..

lemma aff : d.wing.warp.aff b = c.wing.warp.aff a := by
  have e := h.right.aff_slope b.1 (c.wing.warp.aff (a.1, a.2))
  rw [(h.tick _).slope, h.left.slope_aff] at e
  change d.wing.warp.aff (b.1, b.2) = _
  rw [h.snd]
  exact e

lemma bend :
    Aligned c d i t z y (c.wing.warp.bend a) (d.wing.warp.bend b) := by
  rw [Warp.bend, Warp.bend, h.slope]
  exact h.tick _

lemma unbend :
    Aligned c d i t z y (c.wing.warp.unbend a) (d.wing.warp.unbend b) := by
  rw [Warp.unbend, Warp.unbend, h.aff]
  exact h.tick _

lemma signs_bend :
    d.wing.warp.plus (d.wing.warp.bend b) = c.wing.warp.plus (c.wing.warp.bend a) ∧
    d.wing.warp.minus (d.wing.warp.bend b) = c.wing.warp.minus (c.wing.warp.bend a) := by
  rw [h.right.lit.plus h.rp, h.right.lit.minus h.rp,
    h.left.lit.plus h.lp, h.left.lit.minus h.lp, h.offset, h.pat]
  exact ⟨rfl, rfl⟩

lemma signs :
    d.wing.warp.plus b = c.wing.warp.plus a ∧
    d.wing.warp.minus b = c.wing.warp.minus a := by
  have e : c.wing.warp.bend (c.wing.warp.unbend a) = a :=
    Prod.ext rfl (h.left.slope_aff a.1 a.2)
  have f : d.wing.warp.bend (d.wing.warp.unbend b) = b :=
    Prod.ext rfl (h.right.slope_aff b.1 b.2)
  simpa only [e, f] using h.unbend.signs_bend

lemma trail (s) : Trail d.wing b s ↔ Trail c.wing a s := by
  rw [Trail, Trail, (h.tick s).hinge, h.snd]

lemma knit (per : c.Period t z) (j) : IntK (d.wing.knit b.1 j - c.wing.knit a.1 j) := by
  rw [← h.part.knit, h.fst]
  exact (h.left.coherent h.lc).knit_period h.la per j

lemma mask (per : c.Period t z) (s) :
    IntK (d.wing.mask c.ratio s b.1 - c.wing.mask c.ratio s a.1) := by
  have f : d.wing.mask = c.wing.mask := by
    funext _ _ _
    rw [Wing.mask, Wing.mask, h.part.fine, h.right.u, h.left.u, h.thread]
  rw [f, h.fst]
  exact (h.left.coherent h.lc).mask_period h.la per s

lemma knit_shift (hp : 2 * c.fee ≤ p) {u : Launch K} (hu : High p u) :
    d.wing.knit (b.1 + u) - d.wing.knit b.1 = c.wing.knit (a.1 + u) - c.wing.knit a.1 := by
  obtain ⟨_, e⟩ := (h.left.coherent h.lc).knit
  rw [← h.part.knit, e _ h.la, e _ h.lb, e _ (pure_disc h.la (more _ (hu.mono hp))),
    e _ (pure_disc h.lb (more _ (hu.mono hp))), Matrix.mulVec_add, Matrix.mulVec_add,
    add_sub_cancel_left, add_sub_cancel_left]

lemma fine_shift (hp : 2 * c.fee ≤ p) {u : Launch K} (hu : High p u) :
    d.wing.fine (b.1 + u) - d.wing.fine b.1 = c.wing.fine (a.1 + u) - c.wing.fine a.1 := by
  obtain ⟨_, e⟩ := (h.left.coherent h.lc).fine
  rw [← h.part.fine, e _ h.la, e _ h.lb, e _ (pure_disc h.la (more _ (hu.mono hp))),
    e _ (pure_disc h.lb (more _ (hu.mono hp))), dotProduct_add, dotProduct_add,
    add_sub_cancel_left, add_sub_cancel_left]

end Aligned

/-! ## In short windows -/

namespace Short
variable (h : Short c d i t z y a b)
include h

lemma wa : c.wavy y a := ⟨h.la, h.length⟩
lemma wb : d.wavy y b := ⟨h.rb, h.len.mp h.length⟩
lemma lw : c.Wavy a := ⟨y, h.lc, h.wa⟩
lemma rwv : d.Wavy b := ⟨y, h.rc, h.wb⟩
lemma window : a ∈ c.window y := h.left.pattern.window h.wa

lemma halo (hp : 2 * c.fee ≤ p) {u : Coord K} (hu : High p u) :
    Short c d i t z y (a + u) (b + u) :=
  ⟨h.add hp hu, (wavy_disc h.left.pattern h.wa (more _ (hu.mono hp))).2⟩

lemma ray : (d.chord y).pos b = slide t z ((c.chord y).pos a) := by
  rw [← h.part.chord, h.step]
  exact (h.left.safe h.lc).pos_slide h.window ..

lemma play : d.spindle.play b = slide t z (c.spindle.play a) := by
  rw [(h.right.place h.rc h.wb).play, (h.left.place h.lc h.wa).play, h.ray]

lemma depth : d.depth b = c.depth a := by
  rw [Coil.depth, Coil.depth, h.play]
  exact add_zero _

lemma pos : d.wing.chart.pos b = i.pos (c.wing.chart.pos a) := by
  rw [h.left.pos_eq h.lc h.wa, h.right.pos_eq h.rc h.wb, h.ray]
  exact h.motion (h.left.band h.lc h.wa)

lemma w (s) : d.wing.w s b = c.wing.w s a := by
  rw [(h.right.place h.rc h.wb).w, (h.left.place h.lc h.wa).w, h.thread, ← h.part.chord,
    h.step, (h.left.safe h.lc).w_slide h.window]

lemma pol (s) : d.wing.pol s b = c.wing.pol s a := by
  rw [(h.right.place h.rc h.wb).pol, (h.left.place h.lc h.wa).pol, h.thread, ← h.part.chord,
    h.step, (h.left.safe h.lc).pol_slide h.window]

lemma vel [ArcTheory] (u) :
    difZ d.wing.chart.pos b u = i.m *ᵥ difZ c.wing.chart.pos a u := by
  have v : HolAt c.wing.chart.pos a :=
    ((holAt_land h.left.regular (h.left.band h.lc h.wa) _).comp
      ⟨_, (h.left.safe h.lc).pos_rate.hol _ h.window⟩).congr (h.left.germ_pos h.lc h.wa)
  calc
    _ = difZ (fun a => i.pos (c.wing.chart.pos a)) a u := by
      apply difZ_congr_line
      filter_upwards [limZ_line a u (2 * c.fee + 1)] with s hs
      rw [add_sub_cancel_left] at hs
      exact (h.halo le_rfl (hs.high (lt_add_one _))).pos
    _ = _ := by
      have e := (((v.hasDifZ u).linear i.m.mulVecLin).add (.const i.a)).difZ
      rw [add_zero] at e
      exact e

lemma jac [ArcTheory] (s) : d.wing.jac s b = i.m * c.wing.jac s a := by
  rw [h.left.jac, h.right.jac]
  ext j k
  rw [jac4, Matrix.of_apply, h.vel]
  rfl

end Short

def OpenDepth (c d : Coil) (x : K) : Prop :=
  c.taper = d.taper ∨ max c.taper.hi d.taper.hi ≤ x

def Fence (c d : Coil) (p : ℝ) (x : K) : Prop :=
  ∀ ⦃w⦄, High p (w - x) → OpenDepth c d w

lemma Fence.self {x} (h : Fence c d p x) : OpenDepth c d x :=
  h (by rw [sub_self]; exact .zero)

namespace Short
variable (h : Short c d i t z y a b)
include h

lemma lamps (v : OpenDepth c d (c.depth a)) :
    d.wing.chart.light b = c.wing.chart.light a ∧ d.wing.canvas b = c.wing.canvas a := by
  rw [h.left.lit.light h.lw, h.right.lit.light h.rwv, h.left.lit.canvas h.lw,
    h.right.lit.canvas h.rwv, h.crest, h.depth, h.thread]
  rcases v with e|e
  · rw [e]
    exact ⟨rfl, rfl⟩
  · obtain ⟨f, g⟩ := max_le_iff.mp e
    simp only [Signals.light, Signals.canvas,
      Signals.rise_one h.left.taper.upper f, Signals.rise_one h.right.taper.upper g,
      Signals.rise_one h.left.taper.lower (h.left.taper.upper.le.trans f),
      Signals.rise_one h.right.taper.lower (h.right.taper.upper.le.trans g),
      and_self]

lemma patch (per : c.Period t z) (v : OpenDepth c d (c.depth a)) :
    Patch c.ratio i c.wing d.wing a b where
  ruling := h.snd
  pos := h.pos
  hit _ := by rw [h.left.hit, h.right.hit, h.pos]
  shine := h.shine
  canvas := (h.lamps v).2
  hinge := h.hinge
  slope := h.slope
  q := by rw [h.left.q, h.right.q, h.thread, h.pat]
  p := by rw [h.left.p, h.right.p, h.thread, h.pat]
  w := h.w
  pol := h.pol
  theta := by simp [h.left.plain.theta, h.right.plain.theta, IntK.zero]
  knit := h.knit per
  mask := h.mask per

lemma paired [ArcTheory] (per : c.Period t z) (hp : 2 * c.fee ≤ p)
    (v : Fence c d p (c.depth a)) :
    Paired p c.ratio i c.wing d.wing a b where
  halo {u} hu := by
    refine (h.halo hp hu).patch per (v ?_)
    rw [h.left.depth_eq h.lc h.wa, h.left.depth_eq h.lc (h.halo hp hu).wa]
    exact (pos_diff (h.left.safe h.lc) h.window (mem_disc.mp (more a hu))
      (h.left.pattern.broad_lt_two.le.trans hp)).apply 2
  theta_shift _ := by rw [h.left.plain.theta, h.right.plain.theta]; rfl
  knit_shift := h.knit_shift hp
  fine_shift := h.fine_shift hp
  u_shift _ _ := by simp only [h.left.u, h.right.u, Pi.add_apply, mul_add,
      add_sub_cancel_left, h.thread]

end Short

namespace Aligned
variable (h : Aligned c d i t z y a b)
include h

lemma lamps (e : c.taper = d.taper) :
    d.wing.chart.light b = c.wing.chart.light a ∧ d.wing.canvas b = c.wing.canvas a := by
  by_cases v : Price c.fee a.2
  · exact (Short.lamps ⟨h, v⟩ (.inl e))
  · have g := h.right.off (h.len.not.mp v)
    have f := h.left.off v
    exact ⟨g.1.trans f.1.symm, g.2.trans f.2.symm⟩

lemma short (lit : 0 < c.wing.chart.light a) : Short c d i t z y a b := by
  obtain ⟨_, _, g⟩ := h.left.lit.wavy lit
  exact ⟨h, g.2⟩

lemma slopePair (e : c.taper = d.taper) :
    SlopePair i c.wing d.wing a.1 b.1 := by
  intro v
  dsimp only
  intro g
  have k := (h.tick v).unbend
  have f := (k.lamps e).1
  rw [f, or_self] at g
  exact ⟨f, (k.short (Shop.bright_pos g)).pos, (h.tick v).leg⟩

end Aligned

lemma Aligned.long (h : Aligned c c i t z y a b) : c.LongRoll a b where
  pure := h.rp
  center := h.center_eq
  crest := h.crest_eq
  shine := h.shine
  light := (h.lamps rfl).1
  canvas := (h.lamps rfl).2
  hinge := h.hinge
  slope := h.slope
  aff := h.aff
  g := h.g
  leg := h.leg
  plus := h.signs.1
  minus := h.signs.2

lemma Short.roll [ArcTheory] (h : Short c c (c.az t z) t z y a b) : c.Roll t z a b where
  toLongRoll := h.long
  wavy := h.rwv
  play := h.play
  pos := h.pos
  dif_pos := h.vel
  jac := h.jac
  w := h.w
  pol := h.pol

lemma Shell.roll_long (h : Shell c) (ha : c.Pure a.1) (t z : K) :
    c.LongRoll a (c.move a t z) := by
  obtain ⟨y, hy, g⟩ := ha
  exact ((h.az t z).align hy g).long

lemma Shell.roll [ArcTheory] (h : Shell c) (ha : c.Wavy a) (t z : K) :
    c.Roll t z a (c.move a t z) := by
  obtain ⟨y, hy, g⟩ := ha
  exact ((h.az t z).forward hy g).roll

/-! ## Wing comparison -/

open Stave

lemma flash_trail (h : c.Tuned) (ha : Flash c.wing a) {s} (g : Trail c.wing a s) :
    Flash c.wing (a.1, s) := by
  obtain ⟨_, hr⟩ := h.gear_exists
  have ap := (h.legal hr (fun _ _ => rfl)).aperture
  have sh : 0 < c.wing.shine a.1 := lt_of_lt_of_le (by norm_num) ha.shine
  obtain ⟨u, v, cu, cv, hu, hv⟩ := ap.switch sh
  refine ⟨ha.shine, ?_⟩
  rcases g with ⟨le, gate⟩ | ⟨le, gate⟩
  · have e : s ≤ v := le_of_not_ge (fun d => (not_lt_of_ge (ap.mono sh d))
      (gate.trans_eq hv.symm))
    exact (le_min ha.canvas (cv.ge.trans' (by norm_num))).trans (ap.between _ le e)
  · have e : u ≤ s := le_of_not_ge (fun d => (not_lt_of_ge (ap.mono sh d))
      (hu.trans_lt gate))
    exact (le_min (cu.ge.trans' (by norm_num)) ha.canvas).trans (ap.between _ e le)

lemma Shell.flash (h : Shell c) (ha : Flash c.wing a) : Bright (c.wing.chart.light a) := by
  rw [h.light_one (lt_of_lt_of_le (by norm_num) ha.canvas)]
  exact ⟨1, zero_lt_one, by rw [map_one]⟩

structure Region (c d : Coil) (p : ℝ) (U : Set K4) (i : Iso) (full : Bool) : Prop where
  left {a : Coord K} : Bright (c.wing.chart.light a) → c.wing.chart.pos a ∈ U →
    Fence c d p (c.depth a)
  right {b : Coord K} : Bright (d.wing.chart.light b) → i.symm.pos (d.wing.chart.pos b) ∈ U →
    OpenDepth c d (d.depth b)
  closed : c.Closed U
  taper : full = true → c.taper = d.taper

lemma Region.univ (p i) (e : c.taper = d.taper) : Region c d p Set.univ i true where
  left _ _ _ _ := .inl e
  right _ _ := .inl e
  closed _ _ _ _ _ := Set.mem_univ _
  taper _ := e

section
variable {U : Set K4} {full : Bool} [ArcTheory]

lemma Team.light (h : Team c d i t z) (r : Region c d p U i full) :
    LightMatch i U c.wing.chart d.wing.chart where
  left mem ha := by
    obtain ⟨y, hy, g⟩ := h.left.lit.wavy (Shop.bright_pos ha)
    have k := h.forward hy g
    exact ⟨_, (k.lamps (r.left ha mem).self).1, k.pos, k.vel _⟩
  right mem hb := by
    obtain ⟨a, y, k⟩ := h.backward (h.right.lit.wavy (Shop.bright_pos hb))
    exact ⟨_, (k.lamps (by rw [← k.depth]; exact r.right hb mem)).1, k.pos, k.vel _⟩

lemma Short.bridge (h : Short c d i t z y a b) (hc : c.Tuned)
    (r : Region c d p U i full) (per : c.Period t z) (hp : 2 * c.fee ≤ p) (s)
    (ha : Flash c.wing a) (mem : c.wing.chart.pos a ∈ U) :
    BridgePair p c.ratio U i full c.wing d.wing s a b where
  here := h.paired per hp (r.left (h.left.flash ha) mem)
  trail {v} g := by
    rw [h.trail, or_self] at g
    rw [h.left.hit]
    have m := r.closed ha mem g
    have e := h.left.flash (flash_trail hc ha g)
    exact ⟨m, ((h.tick v).short (Shop.bright_pos e)).paired per hp (r.left e m)⟩
  slope e v hv := (h.add hp (hv.pair (High.zero (A := K)))).slopePair (r.taper e)

lemma Team.faces (h : Team c d i t z) (hc : c.Tuned)
    (r : Region c d p U i full) (per : c.Period t z) (hp : 2 * c.fee ≤ p) :
    c.Faces d p U i full where
  light := h.light r
  wing _ := {
    left _ ha mem := by
      rw [h.left.hit] at mem
      obtain ⟨y, hy, g⟩ := h.left.lit.wavy (Shop.bright_pos (h.left.flash ha))
      exact ⟨_, (h.forward hy g).bridge hc r per hp _ ha mem⟩
    right _ hb mem := by
      rw [h.right.hit] at mem
      have e := h.right.flash hb
      obtain ⟨a, y, k⟩ := h.backward (h.right.lit.wavy (Shop.bright_pos e))
      have ha := (k.patch per (by rw [← k.depth]; exact r.right e mem)).flash_iff.mp hb
      rw [k.pos, Iso.pos_symm_pos] at mem
      exact ⟨a, k.bridge hc r per hp _ ha mem⟩
  }

end

lemma period_zero (c : Coil) : c.Period 0 0 := by simp [Coil.Period, IntK.zero]

lemma period_turn (h : Shell c) (hz : Turn (z * c.b.pocketUnit / 3)) : c.Period 0 z := by
  refine ⟨(period_zero c).1, ?_⟩
  unfold Turn at hz
  rw [← mul_div_assoc, mul_comm _ c.mz, mul_div_assoc]
  exact h.thread.int_mz.mul hz

lemma int_sign (e : Bool) : IntK (sign e) := by
  cases e
  · exact .one
  · exact IntK.one.neg

lemma az_all (h : Shell c) (t z : K) :
    ∃ u v, c.az u v = Iso.az t z ∧
      (IntK (t / (2 * K.pi)) → IntK (c.mz * z / (2 * K.pi)) → c.Period u v) := by
  let e := sign c.rev
  have ep : e * e = 1 := by unfold e sign; split <;> norm_num
  let u := e * t / c.b.red / c.b.pocketUnit
  let v := e * z / (c.b.pocketUnit / 3)
  have eq : u * c.b.pocketUnit * c.b.red = e * t := by
    unfold u
    rw [div_mul_cancel₀ _ h.regular.pocketUnit_pos.ne', div_mul_cancel₀ _ h.regular.red_pos.ne']
  have er : v * (c.b.pocketUnit / 3) = e * z :=
    div_mul_cancel₀ _ (div_ne_zero h.regular.pocketUnit_pos.ne' (by norm_num))
  refine ⟨u, v, ?_, ?_⟩
  · change Iso.az (e * u * _ * _) (e * v * _ / _) = _
    rw [mul_assoc e u, mul_assoc e (u * _), eq, mul_div_assoc, mul_assoc e v, er,
      ← mul_assoc e e, ← mul_assoc e e, ep, one_mul, one_mul]
  · intro ht hz
    constructor
    · rw [eq, mul_div_assoc]
      exact (int_sign _).mul ht
    · rw [er, mul_assoc, mul_div_assoc, mul_comm z]
      exact (int_sign _).mul hz

lemma slide_zero (u : K4) : slide 0 0 u = u := by
  ext j
  fin_cases j <;> exact add_zero _

lemma light_az [ArcTheory] (hc : c.Tuned) (t z : K) :
    LightMatch (Iso.az t z) Set.univ c.wing.chart c.wing.chart := by
  have h := shell_tuned hc
  obtain ⟨u, v, e, _⟩ := az_all h t z
  rw [← e]
  exact (h.az u v).light (.univ 0 _ rfl)

lemma faces_az [ArcTheory] (hc : c.Tuned) (hp : 2 * c.fee ≤ p)
    (ht : IntK (t / (2 * K.pi))) (hz : IntK (c.mz * z / (2 * K.pi))) :
    c.Faces c p Set.univ (Iso.az t z) true := by
  have h := shell_tuned hc
  obtain ⟨u, v, e, per⟩ := az_all h t z
  rw [← e]
  exact (h.az u v).faces hc (.univ p _ rfl) (per ht hz) hp

section
variable [ArcTheory] (hc : c.Tuned) (hd : d.Tuned)
  (pat : c.toPattern = d.toPattern) (thread : c.toThread = d.toThread) (part : c.Partners d)
  (hp : 2 * c.fee ≤ p)
include hc hd pat thread part hp

lemma faces_flip (ht : c.taper = d.taper) (hr : c.rev ≠ d.rev) :
    c.Faces d p Set.univ Iso.rev true := by
  refine Team.faces ⟨shell_tuned hc, shell_tuned hd, pat, thread, part, ?_⟩ hc
    (.univ p _ ht) (period_zero c) hp
  intro u hu
  rw [slide_zero, ← pat, Iso.pos_rev]
  exact land_flip hc.pattern.regular hu hr

lemma faces_crop (hr : c.rev = d.rev)
    {U : Set K4} (hcU : c.Closed U)
    (hcx : c.HighZone p (max c.taper.hi d.taper.hi) U)
    (hdx : d.HighZone p (max c.taper.hi d.taper.hi) U) :
    c.Faces d p U Iso.ident false := by
  refine Team.faces ⟨shell_tuned hc, shell_tuned hd, pat, thread, part, ?_⟩ hc
    ⟨?_, ?_, hcU, by simp⟩ (period_zero c) hp
  · intro u _
    rw [slide_zero, ← pat, Iso.pos_ident, hr]
  · exact fun b mem _ hx => .inr (hcx b mem hx)
  · intro _ b mem
    exact .inr (hdx b (by simpa using mem) (by rw [sub_self]; exact .zero))

end

/-! ## Duplicate lifts

All duplications here arise from longitude periods. We allow a wider
range than the actual lights, for tagging branches.
-/

structure Narrow (c : Coil) (y : K) (a : Coord K) : Prop where
  center : c.Center y
  wavy : c.wavy y a
  arc : |(c.chord y).pos a 3 - y| ≤ 100 * c.ℓ

namespace Shell
variable (h : Shell c)
include h

lemma narrow [Jump] (ha : 0 < c.wing.chart.light a) : ∃ y, Narrow c y a := by
  obtain ⟨y, hy, w⟩ := h.lit.wavy ha
  exact ⟨y, hy, w, (h.short hy w ha).1.trans (by linarith only [h.pattern.ℓ_pos])⟩

variable [Scanner] {u v : K4} {x : K}

lemma separates (hy : c.Center y) (hx : c.Center x) (bu : u ∈ c.b.pocketBand)
    (bv : v ∈ c.b.pocketBand) (nu : |u 3 - y| ≤ 100 * c.ℓ) (nv : |v 3 - x| ≤ 100 * c.ℓ)
    (e : land c.b c.rev v = land c.b c.rev u) :
    y = x ∧ ∃ z, Turn (z * c.b.pocketUnit / 3) ∧ v = slide 0 z u := by
  obtain ⟨et, z, ed, t⟩ := (land_eq h.regular bv bu c.rev).mp e
  have b : |y + c.b.a * ((v 3 - u 3) / c.b.a) - x| < c.ribbon.step := by
    rw [mul_div_cancel₀ _ h.regular.a.pos.ne', abs_lt]
    constructor <;> linarith only [h.thread.ribbon.spacing, h.pattern.ℓ_pos,
      abs_le.mp nu, abs_le.mp nv]
  obtain ⟨f, g⟩ := Scanner.separate h.pattern h.thread.ribbon hy hx t b
  rw [div_eq_iff h.regular.a.pos.ne', zero_mul, sub_eq_zero] at g
  refine ⟨f, _, z, ?_⟩
  ext j
  fin_cases j
  · exact et.trans (add_zero _).symm
  · exact (add_sub_cancel _ _).symm
  · exact ed.trans (add_zero _).symm
  · exact g.trans (add_zero _).symm

lemma both (ha : Narrow c y a) (hb : Narrow c x b)
    (e : c.wing.chart.pos b = c.wing.chart.pos a) :
    y = x ∧ ∃ z, Turn (z * c.b.pocketUnit / 3) ∧ Short c c .ident 0 z y a b := by
  rw [h.pos_eq ha.center ha.wavy, h.pos_eq hb.center hb.wavy] at e
  obtain ⟨rfl, z, t, g⟩ := h.separates ha.center hb.center (h.band ha.center ha.wavy)
    (h.band hb.center hb.wavy) ha.arc hb.arc e
  refine ⟨rfl, z, t, ⟨h.turn t, ha.center, ha.wavy.1, ?_⟩, ha.wavy.2⟩
  have k := h.safe ha.center
  have d := h.pattern.window ha.wavy
  rw [← k.back_pos (h.pattern.window hb.wavy), g, k.back_slide (k.region d), k.back_pos d]

variable [Jump]

lemma twins (g : c.wing.chart.Same b a) :
    ∃ y z, Turn (z * c.b.pocketUnit / 3) ∧ Short c c .ident 0 z y a b := by
  obtain ⟨_, ha⟩ := h.narrow g.right
  obtain ⟨_, hb⟩ := h.narrow g.left
  exact ⟨_, (h.both ha hb g.pos).2⟩

lemma duplicate (ha : 0 < c.wing.chart.light a) (hb : 0 < c.wing.chart.light b)
    (e : c.wing.chart.pos b = c.wing.chart.pos a) :
    ∃ z, Turn (z * c.b.pocketUnit / 3) ∧ b = c.move a 0 z := by
  obtain ⟨y, z, t, k⟩ := h.twins ⟨hb, ha, e⟩
  exact ⟨z, t, k.step.trans (h.move k.lc k.la ..).symm⟩

lemma soundDeck : Shop.SoundDeck c.wing.chart := by
  intro b a g
  obtain ⟨_, _, _, k⟩ := h.twins g
  exact ⟨by rw [k.fst, shift_two], k.snd⟩

lemma deck [ArcTheory] {r} (hr : c.Fits r) (u : UniformZ r.b c.wing.chart.light)
    (lit : Bright (c.wing.chart.light b)) (g : c.wing.chart.Same b a) :
    c.wing.Deck r b a := by
  obtain ⟨y, z, t, k⟩ := h.twins g
  have pair := k.paired (period_turn h t) (h.twice hr) (fun _ _ => .inl rfl)
  refine {
    shift := ?_
    g := fun s => (k.tick s).g
    leg := fun s => (k.tick s).leg
    shine := k.shine
    canvas := pair.patch.canvas
    hinge := k.hinge
    skew := fun _ => by rw [h.plain.skew]; rfl
    unskew := fun _ => by rw [h.plain.unskew]; rfl
    drift := fun _ => by rw [h.plain.drift]; rfl
    undrift := fun _ => by rw [h.plain.undrift]; rfl
    q := pair.patch.q
    p := pair.patch.p
    w := k.w
    pol := k.pol
    theta := pair.patch.theta
    knit := pair.patch.knit
    mask := fun s => by rw [hr.ratio]; exact pair.patch.mask s
    theta_shift := pair.theta_shift
    knit_shift := pair.knit_shift
    fine_shift := pair.fine_shift
    u_shift := pair.u_shift }
  intro v hv
  have e := Shop.bright_pos (h.bright u lit (more _ hv))
  have f := k.halo (h.twice hr) hv
  exact ⟨e, e.trans_eq f.long.light, f.pos.trans (Iso.pos_ident _)⟩

end Shell

/-! ## Return theorem -/

open Breeze.Spin

lemma compact (h : c.Tuned) : Compact c.wing.chart where
  pad d := (h.support (not_and_or.mp d)).1
  back j _ _ d e := ((h.support (not_and_or.mp d)).2 j).1.trans
    ((h.support (not_and_or.mp e)).2 j).1.symm
  share j _ _ d e := ((h.support (not_and_or.mp d)).2 j).2.trans
    ((h.support (not_and_or.mp e)).2 j).2.symm

lemma clear_nonneg (h : c.Tuned) {w} (g : c.Clear w) : 0 ≤ w := by
  have e := g.1
  unfold Coil.slack at e
  price [e, (shell_tuned h).fees]

omit [Zoom] in
theorem makeReturn [ArcTheory] [ElemTheory] [Jump] [Scanner] : Return where
  breeze_legal h _ hr _ hg := wing_legal (h.quality hr (Fin 3)) (v := 0) (h.legal hr hg)
  breeze_quality h _ hr := wing_quality (clear_nonneg h hr.fee)
    (h.quality hr (Fin 3)) (fun _ => compact h) _ _
  breeze_chart h _ hw := chart_quality (clear_nonneg h hw)
    (by price [h.pattern.cost_pos]) (h.chart hw (Fin 3)) (fun _ => compact h) _ _
  light_az := light_az
  faces_az h _ hp _ _ := faces_az h hp
  faces_flip a b pa th pt _ hp := faces_flip a b pa th pt hp
  faces_crop a b pa th pt _ hp r _ c _ := faces_crop a b pa th pt hp r c
  exists_az h t z :=
    let ⟨_, _, e, _⟩ := az_all (shell_tuned h) t z
    ⟨_, _, e⟩
  move_add h := (shell_tuned h).move_add
  roll h := (shell_tuned h).roll
  roll_long h := (shell_tuned h).roll_long
  duplicate h := (shell_tuned h).duplicate

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Geo.Stubs.makeReturn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Stubs
