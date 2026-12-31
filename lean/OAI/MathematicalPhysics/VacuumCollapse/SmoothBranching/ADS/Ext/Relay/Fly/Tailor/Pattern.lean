module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Lining
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Finance
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorRGeometryGlideTheatreFade
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Apertures on the glider pencils: construction

See ADS, `rgeo` and `dann` (the glider arcs and their handoff to
other layers); `Glide.Face` for view coordinates. This directory
implements `Glide.Lining`.

We knit together

* **radial** lights (alternating strips, also used in setting
  optical parameters);
* **angular** lights admitting points on an arc between mouths.
  Shorten the arc at shallower depths, for some of the lights.

Give each system of lights a stack of increasingly generous mask
margins. Use only label depth and flight time, with exactly the
same recipe for the reversal partners.

This file includes

* the formula (`Kit`), both real and zoom versions;
* recipe for a whole piece (with sleeves);
* modeling;
* elementary bounds (including the alternating coverage criterion
  `timing`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Tailor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith
open Ultra ZoomCalc Stage Silo DSL T.Glide

/-! ## Palette -/

/-- Two scalar ingredients. -/
class Pigment (A : Type) where
  step : A → A
  pi : A

instance : Pigment ℝ := ⟨Real.smoothTransition, Real.pi⟩
instance [Zoom] : Pigment K := ⟨K.smoothTransition, K.pi⟩

open Pigment

/-- Inputs on one color. -/
structure Kit (A : Type) where
  h : Hall A
  w : D.Dial A
  m : Model
  i : Bool
  tape : Strip.Tape A
  gain : A → A

namespace Kit
section
variable {A : Type} [Field A] [LinearOrder A] [Pigment A]
variable (k : Kit A)

/-- Distances in `s` from hinge to each mouth. For a paired *long*
arc the convention uses the north arc; reflecting it exchanges
the left and right. -/
def spanOf (m : Model) (b : Ann A) (right : Bool) := match m with
  | .right => b.offR
  | .left => b.offL
  | .long => pi / 2 - (if right then b.offL else b.offR)

def span := spanOf k.m k.h.ann

/-- The two clearances in pocket angle, assuming pitch gives level
`x` and affine time along the pencil is `t`. -/
def west (x t : A) := k.h.ann.a * (k.span false + k.gain x * t)
def east (x t : A) := k.h.ann.a * (k.span true - k.gain x * t)

def yaw (x t : A) := min (k.west x t) (k.east x t)

/-- Radial shade. -/
def strip (r : A) := k.tape.shade r k.i

/-- Time gauge. -/
def clock (t : A) := 4 * t / k.w.Δ

/-- Two overlapping deck windows, for tagging. -/
def center (j : Branch) : A := if j.val = 0 then -(3/2) else 3/2
def pane (j : Branch) (z : A) := step (3+(z-center j)) * step (3-(z-center j))

/-- Projection of coordinates onto depth and flight time. -/
def plane (z : Coord A) : A × A := (level k.h.ann z.1, z.2)

/-- Band, as a function on actual positions. -/
def band (x : Fin 4 → A) := (k.h.level x * k.w.Δ ^ 3)^2

variable [Request] [Design] [Block]

/-- In K: `gapAt` or `gap`. -/
def target (short : Bool) (x : A) :=
  let g := k.h.d ^ s 611
  if short then
    let t := step (20 * (x / k.w.Hdiam - 0.25))
    t * g + (1-t) * k.w.edge k.h.ann 435
  else g

/-- Applied at the worst of the two mouth clearances. When we
need analytic formulas we'll also apply this separately on each
side: as one switch happens, there's ample room on the other side. -/
def gate (short : Bool) (b x y : A) :=
  step (b + (y - k.target short x) / k.w.Δ)

/-- Paint with two buffers, radial and angular.

* Radial support within radius `r` in strip coordinates
  around on-duty posts;
* angular support where margin is at least `target - b*Δ`.

Equals one if inside both limits by a unit (one Δ for the angular limit).
-/
def wash (short : Bool) (r b x t : A) :=
  k.strip r x * k.gate short b x (k.yaw x t)

/-- Color table. `true` = shorten the arc. -/
def dye : Tint → A × A → A
  | .shine, z => k.strip 28 z.1
  | .canvas, z => k.wash true 29 1 z.1 z.2
  | .light, z => k.wash true 30 2 z.1 z.2
  | .mark i, z => k.wash i 31 5 z.1 z.2
  | .radial, z => k.strip 31 z.1
  | .haze i, z => k.wash i 32 6 z.1 z.2
  | .flag, z => k.wash false 32 6 z.1 z.2
  | .ink, z => k.wash false 34 8 z.1 z.2
  | .hinge, z => step (k.clock z.2)
  | .plus, z => step (2 - k.clock z.2)
  | .minus, z => step (1 + k.clock z.2)

/-- Activation for tags, at a halfway margin between the flag and
the ink. -/
def label (z : A × A) := k.wash false 33 7 z.1 z.2

def tag (j : Branch) (z : Coord A) :=
  k.label (k.plane z) * pane j (z.1 0)

def paint (t : Tint) (z : Coord A) := k.dye t (k.plane z)

def stamp (f : Half A) : Half A := { f with
  win := { f.win with tag := k.tag }
  shine := fun l => k.paint .shine (l,0)
  canvas := k.paint .canvas
  light := k.paint .light
  mark := fun i => k.paint (.mark i)
  haze := fun i => k.paint (.haze i)
  flag := k.paint .flag
  ink := k.paint .ink
  hinge := k.paint .hinge
  plus := k.paint .plus
  minus := k.paint .minus }

end

def drum [Zoom] (k : Kit K) : Drum := ⟨k.gain, k.strip 26, k.strip 28⟩

end Kit

/-! ## Installing the recipe -/

variable [Request] [Design] [Forecast] [Block]

section
variable [Spindle]

def raw (p : Print) (k : Crop) (j : Year.Color) : Kit ℝ :=
  ⟨p.hall, p.year.dial, model j, shade j, (Spindle.wheelRaw p).tape k, Spindle.gainRaw p k j⟩

def deckRaw (p : Print) (l : Ledger ℝ) (j : Year.Color) : Deck ℝ where
  half k e := (raw p k j).stamp (Spindle.bareRaw p l k j e)
  band k := (raw p k j).band

section
variable [Zoom]

def projectDial (x : Hy (D.Dial ℝ)) : D.Dial K :=
  letI : Zero (D.Dial K) := ⟨⟨0,0,0,0,0,0⟩⟩
  readExt x

def zoomKit (h : Hall K) (w : D.Dial K) (p : Hy Print) (k : Crop) (j : Year.Color) : Kit K :=
  ⟨h, w, model j, shade j, (Spindle.wheel p).tape k, Spindle.speed p k j⟩

def kit (t : Ticket) := zoomKit t.hall t.slip.dial t.print

def shadow (p : Hy Print) :=
  zoomKit (shadowCard p).hall (projectDial p.year.dial) p

def deck (p : Hy Print) (l : Ledger K) (j : Year.Color) : Deck K where
  half k e := (shadow p k j).stamp (Spindle.bare p l k j e)
  band k := (shadow p k j).band

def pattern (a : Take) := kit a.b.toTicket a.crop a.color
def stamped (a : Take) (e : Bool) (v : K) :=
  (pattern a).stamp (spindleBare a e v)

end

variable [Fabric]

/-- Glider piece. -/
@[instance_reducible] def makeShow : Fly.Show where
  piece :=
    { colors := Fly.colors, slots := Finset.range 4, slot := Fly.slot
      deckRaw := deckRaw, deckK := deck
      sleeveRaw := Fabric.real, sleeveK := Fabric.zoom }
  colors := rfl
  slots := rfl
  slot := rfl
  drum t k j := (kit t k j).drum

attribute [local instance] makeShow

theorem makeLaced : Laced := ⟨rfl, rfl⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Fly.Tailor.makeShow
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Fly.Tailor.makeLaced

end

lemma shadow_eq [Spindle] [Zoom] (a : Take)
    (hc : (shadowCard a.b.print).hall = a.b.hall)
    (hw : Reads a.b.slip.dial a.b.print.year.dial) :
    shadow a.b.print a.crop a.color = pattern a := by
  let : Zero (D.Dial K) := ⟨⟨0,0,0,0,0,0⟩⟩
  have ew : projectDial a.b.print.year.dial = a.b.slip.dial := readExt_eq hw
  rw [shadow, hc, ew]
  rfl

/-! ## Rendering -/

namespace Kit
variable [Zoom]

omit [Forecast]
omit [Request] [Design] [Block] in
lemma reads_spanOf (m : Model) {b : Ann K} {B : Hy (Ann ℝ)}
    (l : b.Link B) (i : Bool) :
    Reads (spanOf m b i) (spanOf m B i) := by
  cases m with
  | right => exact l.offR
  | left => exact l.offL
  | long =>
    have r := Reads.pi_const.div (.ofNat 2) (by norm_num)
    cases i
    · exact r.sub l.offR
    · exact r.sub l.offL

/-- Compatibility of inputs at zoom and real levels. -/
structure Link (k : Kit K) (L : Hy (Kit ℝ)) : Prop where
  hall : k.h.Link L.h
  dial : k.w.Renders L.w
  span (i) : Reads (k.span i) (L.span i)
  gain : Models k.gain L.gain
  strip {r} {R : Hy ℝ} : Reads r R → r ∈ Set.Icc (0:K) 49 →
    Models (k.strip r) (L.strip R)
  delta : k.w.Δ ≠ 0
  diam : k.w.Hdiam ≠ 0

namespace Link
variable {k : Kit K} {L : Hy (Kit ℝ)}
variable (h : k.Link L) {x t : K} {X T : Hy ℝ}
include h
section
omit [Block]
lemma yaw (a : Reads x X) (b : Reads t T) :
    Reads (k.yaw x t) (L.yaw X T) :=
  let d := (h.gain.reads_univ a).mul b
  (h.hall.ann.a.mul ((h.span false).add d)).min (h.hall.ann.a.mul ((h.span true).sub d))

lemma clock (b : Reads t T) : Reads (k.clock t) (L.clock T) :=
  ((Reads.ofNat 4).mul b).div h.dial.Δ h.delta

lemma band : Models k.band L.band :=
  fun _ _ _ a =>
    let rx := h.hall.ann.a.mul ((h.hall.ann.pitch.reads_univ a).sub h.hall.ann.pdag)
    (rx.mul (h.dial.Δ.pow 3)).pow 2

lemma plane : Models k.plane L.plane :=
  fun _ _ _ a =>
    ⟨h.hall.ann.a.mul ((a.fst.apply 2).neg.sub h.hall.ann.pdag), a.snd⟩

end

lemma target (a : Reads x X) (s' : Bool) :
    Reads (k.target s' x) (L.target s' X) := by
  have g := h.hall.d.pow (s 611)
  cases s'
  · exact g
  have two : (2:K) ≠ 0 := by norm_num
  have quarter : Reads (0.25 : K) 0.25 := by
    rw [show (0.25:K) = 1/4 by karith]
    exact (Reads.one.div (.ofNat 4) (by norm_num)).congr (.of_forall (by norm_num))
  have d : Reads k.w.Hdiam L.w.Hdiam :=
    ((Reads.natCast (c 42)).div (.ofNat 2) two).mul h.dial.W
  have t := ((Reads.ofNat 20).mul ((a.div d h.diam).sub quarter)).smoothTransition
  have e := ((h.hall.ann.a.mul h.hall.ann.door).div (.ofNat 2) two).sub
    ((Reads.ofNat 435).mul h.dial.Δ)
  exact (t.mul g).add ((Reads.one.sub t).mul e)

lemma wash (s' : Bool) {r b : K} {R B : Hy ℝ} (p : Reads r R) (q : Reads b B)
    (hr : r ∈ Set.Icc (0:K) 49) (a : Reads x X) (c : Reads t T) :
    Reads (k.wash s' r b x t) (L.wash s' R B X T) :=
  ((h.strip p hr).reads_univ a).mul
    (q.add (((h.yaw a c).sub (h.target a s')).div h.dial.Δ h.delta)).smoothTransition

lemma dye (i : Tint) : Models (k.dye i) (L.dye i) := by
  intro z _ Z a
  cases i with
  | shine => exact (h.strip (r := 28) (.ofNat 28) ⟨by karith, by karith⟩).reads_univ a.fst
  | radial => exact (h.strip (r := 31) (.ofNat 31) ⟨by karith, by karith⟩).reads_univ a.fst
  | hinge => exact (h.clock a.snd).smoothTransition
  | plus => exact ((Reads.ofNat 2).sub (h.clock a.snd)).smoothTransition
  | minus => exact (Reads.one.add (h.clock a.snd)).smoothTransition
  | canvas => exact h.wash _ (.ofNat 29) .one ⟨by karith, by karith⟩ a.fst a.snd
  | _ =>
    apply h.wash _ _ _ ⟨by karith, by karith⟩ a.fst a.snd
    all_goals exact .ofNat _

lemma label : Models k.label L.label :=
  fun _ _ _ a => h.wash _ (.ofNat 33) (.ofNat 7) ⟨by karith, by karith⟩ a.fst a.snd

omit h [Request] [Design] [Block] in
lemma pane_reads (j : Branch) (a : Reads x X) :
    Reads (pane j x) (pane j X) := by
  have v := (Reads.ofNat (A := K) 3).div (.ofNat 2) (by norm_num)
  have c : Reads (center j : K) (center j) := by
    by_cases hz : j.val = 0
    · simp only [center, ite_eq_left hz]; exact v.neg
    · simp only [center, ite_eq_right hz]; exact v
  exact ((Reads.ofNat 3).add (a.sub c)).smoothTransition.mul
    ((Reads.ofNat 3).sub (a.sub c)).smoothTransition

lemma tag (j) : Models (k.tag j) (L.tag j) :=
  fun _ _ _ a => (h.label.reads_univ (h.plane.reads_univ a)).mul (pane_reads j (a.fst.apply 0))

lemma paint (i) : Models (k.paint i) (L.paint i) :=
  fun _ _ _ a => (h.dye i).reads_univ (h.plane.reads_univ a)

lemma render {f : Half K} {F : Hy (Half ℝ)}
    (m : f.BareRender F) : (k.stamp f).Render (L.stamp F) where
  bare :=
    ⟨m.hit, m.tau, m.port, m.window, m.origin,
      m.metric, m.guide_q, m.guide_lead, m.guide_j,
      m.tile, m.base, m.tilt, m.focus, m.bias, m.pos, m.q, m.p, m.knit, m.fine⟩
  tag := h.tag
  ink := h.paint .ink
  light := h.paint .light
  flag := h.paint .flag
  canvas := h.paint .canvas
  hinge := h.paint .hinge
  plus := h.paint .plus
  minus := h.paint .minus
  shine := fun _ _ _ a => (h.paint .shine).reads_univ ⟨a,.zero⟩

end Link
end Kit

section
variable [Zoom] [Spindle]

abbrev rawPattern (a : Take) : Hy (Kit ℝ) := raw a.b.print a.crop a.color

lemma models_strip {p : Ticket} (crop : Crop) (j : Year.Color)
    (t : (Spindle.wheel p.print).Tapes (Spindle.wheelRaw p.print))
    {r : K} {R : Hy ℝ} (rr : Reads r R) (hr : r ∈ Set.Icc (0:K) 49) :
    Models ((kit p crop j).strip r) ((raw p.print crop j).strip R) := by
  obtain ⟨_, _, _, link, eq⟩ := t.spec crop
  change Models (((Spindle.wheel p.print).tape crop).shade r (shade j)) _
  rw [eq]
  exact link.shade rr hr _

lemma link {a : Take} (op : Opened a)
    (lh : a.b.hall.Link a.b.print.hall)
    (ld : Reads a.b.slip.dial a.b.print.year.dial)
    (d : a.b.slip.dial.Δ ≠ 0)
    (dh : a.b.slip.dial.Hdiam ≠ 0) :
    (pattern a).Link (rawPattern a) :=
  ⟨lh, ld, Kit.reads_spanOf (model a.color) lh.ann,
    op.gain, fun rr hr => models_strip _ _ op.tapes rr hr, d, dh⟩

end

/-! ## Elementary bounds -/
section

omit [Forecast]
variable [Zoom]

omit [Request] [Design] [Block] in
theorem positive {x : K} (h : Stave.Bright x) : 0 < x := by
  obtain ⟨c, p, h⟩ := h
  exact ((map_zero K.real).symm.trans_lt (K.real_strictMono p)).trans_le h

section
omit [Request] [Design] [Block]

theorem step_range (x : K) : step x ∈ Set.Icc 0 1 :=
  ⟨K.smoothTransition.nonneg x, K.smoothTransition.le_one x⟩

theorem step_active {x : K} (h : step x ≠ 0) : 0 < x :=
  lt_of_not_ge fun e => h (K.smoothTransition.zero_of_nonpos e)

theorem step_one {x : K} (h : 1 ≤ x) : step x = 1 :=
  K.smoothTransition.one_of_one_le h

theorem step_mono : Monotone (step : K → K) :=
  K.smoothTransition.monotone

theorem mul_icc {x y : K} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    x*y ∈ Set.Icc 0 1 :=
  ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

end

/-- Relative placement of the margins at glider scale. -/
structure Bounds (h : Hall K) (w : D.Dial K) : Prop where
  a : 0 < w.a
  delta : 0 < w.Δ
  diam : 0 < w.Hdiam
  tiny : w.Δ ≤ 1 / 10^20
  tip_range : tip h ∈ Set.Ioc 0 1
  gap_big : 1000 * w.Δ ≤ gap h
  door : 100 * gap h ≤ h.ann.a * h.ann.door
  offR : 10 * h.ann.door < h.ann.offR ∧ h.ann.offR < 1/100
  offL : 10 * h.ann.door < h.ann.offL ∧ h.ann.offL < 1/100
  scale : h.ann.a ∈ Set.Ioc 0 1

omit [Request] [Design] [Block] in
theorem pi_bounds : 31/10 ≤ K.pi ∧ K.pi ≤ 32/10 := by
  have nz : (10:K) ≠ 0 := by norm_num
  constructor
  · exact ((Reads.ofNat 31).div (.ofNat 10) nz).le .pi_const
      (.of_forall (le_trans (by norm_num) Real.pi_gt_d2.le))
  · exact Reads.pi_const.le ((Reads.ofNat 32).div (.ofNat 10) nz)
      (.of_forall (Real.pi_lt_d2.le.trans (by norm_num)))

namespace Bounds
variable {h : Hall K} {w : D.Dial K} (b : Bounds h w)
include b

theorem gap_pos : 0 < gap h := by karith [b.delta, b.gap_big]

theorem door_pos : 0 < h.ann.door :=
  pos_of_mul_pos_right (show 0 < h.ann.a * h.ann.door by karith [b.gap_pos, b.door]) b.scale.1.le

theorem gap_room : gap h ≤ w.edge h.ann 435 ∧ w.edge h.ann 435 ≤ h.ann.a * h.ann.door := by
  unfold D.Dial.edge
  constructor <;> karith [b.door, b.gap_big, b.delta]

theorem door_le : h.ann.a * h.ann.door ≤ 1 :=
  (mul_le_of_le_one_left b.door_pos.le b.scale.2).trans (by karith [b.offR.1, b.offR.2])

theorem gapAt_bounds (x : K) :
    gap h ≤ gapAt h w x ∧ gapAt h w x ≤ w.edge h.ann 435 := by
  let t := K.smoothTransition (20 * (x / w.Hdiam - 0.25))
  have p : 0 ≤ t := K.smoothTransition.nonneg _
  have q : t ≤ 1 := K.smoothTransition.le_one _
  show gap h ≤ t * gap h + (1-t) * w.edge h.ann 435 ∧
    t * gap h + (1-t) * w.edge h.ann 435 ≤ _
  constructor
  · karith [q*b.gap_room.1]
  · karith [p*b.gap_room.1]

theorem span (m : Model) (i : Bool) :
    Kit.spanOf m h.ann i ∈ Set.Icc (10 * h.ann.door) (range h m) := by
  have rp : 0 ≤ h.ann.offR := by karith [b.offR.1, b.door_pos]
  have lp : 0 ≤ h.ann.offL := by karith [b.offL.1, b.door_pos]
  cases m <;> simp only [Kit.spanOf, range]
  · exact ⟨b.offR.1.le, by karith [rp]⟩
  · exact ⟨b.offL.1.le, by karith [lp]⟩
  · change K.pi/2 - _ ∈ _
    split
    · exact ⟨by karith [pi_bounds.1, b.offL.1, b.offL.2], by karith [lp]⟩
    · exact ⟨by karith [pi_bounds.1, b.offR.1, b.offR.2], by karith [rp]⟩

theorem lap (m) : range h m ≤ 2 := by
  cases m <;> simp only [range]
  · karith [b.offR.2]
  · karith [b.offL.2]
  · karith [pi_bounds.2]

end Bounds

namespace Kit

/-- Basic assumptions for the geometry and range of the lamps.
Depth cutoffs will be imposed when we check the shelf depth. -/
structure Good (k : Kit K) : Prop extends Bounds k.h k.w where
  speed (x) : k.gain x ∈ Set.Icc 0.99 1.01
  good : k.tape.Good

namespace Good
variable {k : Kit K} (g : k.Good)
include g

lemma target_bounds (s : Bool) (x : K) :
    k.target s x ∈ Set.Icc (gap k.h) (k.h.ann.a * k.h.ann.door) := by
  cases s
  · exact ⟨le_rfl, g.gap_room.1.trans g.gap_room.2⟩
  · exact ⟨(g.gapAt_bounds x).1, (g.gapAt_bounds x).2.trans g.gap_room.2⟩

lemma target_false (s : Bool) (x : K) :
    k.target false x ≤ k.target s x := (g.target_bounds s x).1

lemma target_true (s : Bool) (x : K) :
    k.target s x ≤ k.target true x := by
  cases s
  · exact g.target_false ..
  · exact le_rfl

lemma speed_pos (x) : 0 < k.gain x := by karith [(g.speed x).1]

variable {s : Bool} {b r x t : K}

lemma strip_range (r x) : k.strip r x ∈ Set.Icc 0 1 :=
  g.good.range ..

lemma wash_range (s r b x t) : k.wash s r b x t ∈ Set.Icc 0 1 :=
  mul_icc (g.strip_range ..) (step_range _)

lemma dye_range (i z) : k.dye i z ∈ Set.Icc 0 1 := by
  cases i with
  | radial | shine => exact g.strip_range ..
  | hinge | plus | minus => exact step_range _
  | _ => exact g.wash_range ..

lemma tag_range (j z) : k.tag j z ∈ Set.Icc 0 1 :=
  mul_icc (g.wash_range ..) (mul_icc (step_range _) (step_range _))

lemma wash_le : k.wash s r b x t ≤ k.strip r x :=
  mul_le_of_le_one_right (g.strip_range ..).1 (step_range _).2

lemma wash_angle (ha : 0 < k.wash s r b x t) :
    k.target s x - b * k.w.Δ < k.yaw x t := by
  have gate : k.gate s b x (k.yaw x t) ≠ 0 := right_ne_zero_of_mul ha.ne'
  have u := step_active gate
  have p : -b < (k.yaw x t - k.target s x) / k.w.Δ := by karith [u]
  karith [(lt_div_iff₀ g.delta).mp p]

lemma level_gate {y : K} (h : k.target s x - (b-1) * k.w.Δ ≤ y) :
    k.gate s b x y = 1 :=
  have p : 1-b ≤ (y - k.target s x) / k.w.Δ :=
    (le_div_iff₀ g.delta).mpr (by karith [h])
  step_one (by karith [p])

lemma level_wash (h : k.target s x - (b-1) * k.w.Δ ≤ k.yaw x t) :
    k.wash s r b x t = k.strip r x := by
  rw [wash, g.level_gate h, mul_one]

lemma enlarge_strip {r' : K} (h : 0 < k.strip r x) (l : 26 ≤ r) (u : r ≤ 49)
    (step : r+1 ≤ r') : k.strip r' x = 1 := by
  obtain ⟨c,gc⟩ := g.good.active (by karith [l]) h.ne'
  exact ((gc.mono g.good u).shade g.good _).trans
    (gc.taper_one g.good (by karith [l, step]) (by karith [step]))

lemma enlarge {s' : Bool} {r' b' : K} (h : 0 < k.wash s r b x t)
    (hs : k.target s' x ≤ k.target s x)
    (l : 26 ≤ r) (u : r ≤ 49) (rr : r+1 ≤ r') (bb : b+1 ≤ b') :
    k.wash s' r' b' x t = 1 :=
  (g.level_wash (by karith [g.wash_angle h, hs, bb*g.delta])).trans
    (g.enlarge_strip (h.trans_le g.wash_le) l u rr)

lemma hinge_clearance (ht : |t| ≤ k.w.Δ) :
    k.h.ann.a * k.h.ann.door ≤ k.yaw x t := by
  have m : |k.gain x * t| ≤ 2 * k.w.Δ := by
    rw [abs_mul, abs_of_pos (g.speed_pos x)]
    exact mul_le_mul (by karith [(g.speed x).2]) ht (abs_nonneg _) (by karith)
  have d : 2*k.w.Δ ≤ k.h.ann.door := by
    karith [g.door, g.gap_big, g.delta, g.door_pos*g.scale.2]
  apply le_min <;> apply mul_le_mul_of_nonneg_left _ g.scale.1.le <;> unfold span
  · karith [(g.span k.m false).1, (abs_le.mp m).1, d, g.door_pos]
  · karith [(g.span k.m true).1, (abs_le.mp m).2, d, g.door_pos]

lemma plateau (ht : |t| ≤ k.w.Δ) (hb : 1 ≤ b) :
    k.wash s r b x t = k.strip r x :=
  g.level_wash (by karith [g.hinge_clearance (x := x) ht, (g.target_bounds s x).2, hb*g.delta])

lemma west_mono : Monotone (k.west x) := fun _ _ h =>
  mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h (g.speed_pos x).le)) g.scale.1.le

lemma east_anti : Antitone (k.east x) := fun _ _ h =>
  mul_le_mul_of_nonneg_left (sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_left h (g.speed_pos x).le)) g.scale.1.le

lemma gate_mono : Monotone (k.gate s b x) := fun _ _ h =>
  step_mono (add_le_add le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub h le_rfl) g.delta.le))

/-! ### Unimodality in flight time

The yaw is quasiconcave as a minimum of two monotone-in-one-direction
values, and the wash tracks it monotonically. We also have a
plateau through the hinge.
-/

lemma between {t u v : K} (h : t ≤ u) (h' : u ≤ v) :
    min (k.wash s r b x t) (k.wash s r b x v) ≤ k.wash s r b x u := by
  have y : min (k.yaw x t) (k.yaw x v) ≤ k.yaw x u :=
    le_min (min_le_of_left_le ((min_le_left ..).trans (g.west_mono h)))
      (min_le_of_right_le ((min_le_right ..).trans (g.east_anti h')))
  have hs : Monotone (fun z => k.strip r x * k.gate s b x z) :=
    fun _ _ h => mul_le_mul_of_nonneg_left (g.gate_mono h) (g.strip_range ..).1
  exact (hs.map_min ..).symm.trans_le (hs y)

lemma stretch {t u : K} (h : u ∈ Set.uIcc 0 t) (hb : 1 ≤ b) :
    k.wash s r b x t ≤ k.wash s r b x u := by
  have p : k.wash s r b x t ≤ k.wash s r b x 0 :=
    g.wash_le.trans (g.plateau (by rw [abs_zero]; exact g.delta.le) hb).ge
  rcases Set.mem_uIcc.mp h with ⟨l,h⟩|⟨l,h⟩
  · exact (le_min p le_rfl).trans (g.between l h)
  · exact (le_min le_rfl p).trans (g.between l h)

/-- We can use a product instead of the minimum-based switch. -/
lemma gate_split (hb : 1 ≤ b) :
    k.gate s b x (k.yaw x t) =
      k.gate s b x (k.west x t) * k.gate s b x (k.east x t) := by
  have y := g.hinge_clearance (x := x) (show |(0:K)| ≤ k.w.Δ by
    rw [abs_zero]; exact g.delta.le)
  have p : k.target s x - (b-1)*k.w.Δ ≤ k.yaw x 0 := by
    karith [y, (g.target_bounds s x).2, hb*g.delta]
  rw [yaw, g.gate_mono.map_min]
  rcases le_total 0 t with a|a
  · rw [g.level_gate (le_trans p ((min_le_left ..).trans (g.west_mono a))),
      one_mul]
    exact min_eq_right (step_range _).2
  · rw [g.level_gate (le_trans p ((min_le_right ..).trans (g.east_anti a))),
      mul_one]
    exact min_eq_left (step_range _).2

/-! ### Exposure -/

lemma yaw_pos (h : 0 < k.wash s r b x t) (hb : b ≤ 8) : 0 < k.yaw x t := by
  karith [g.wash_angle h, (g.target_bounds s x).1, g.gap_big, g.delta, hb*g.delta]

lemma travel (h : 0 < k.yaw x t) :
    |k.gain x * t| ≤ range k.h k.m ∧ |t| ≤ 4 := by
  have west : 0 < k.span false + k.gain x * t :=
    pos_of_mul_pos_right (lt_min_iff.mp h).1 g.scale.1.le
  have east : 0 < k.span true - k.gain x * t :=
    pos_of_mul_pos_right (lt_min_iff.mp h).2 g.scale.1.le
  unfold span at west east
  have trip : |k.gain x * t| ≤ range k.h k.m :=
    abs_le.mpr ⟨by karith [west, (g.span k.m false).2], by karith [east, (g.span k.m true).2]⟩
  refine ⟨trip, ?_⟩
  rw [abs_mul, abs_of_pos (g.speed_pos x)] at trip
  karith [trip, g.lap k.m, (g.speed x).1*abs_nonneg t]

/-! ## The stamped half -/

variable {f : Half K} {z : Coord K}

theorem haze_light (i) (h : 0 < (k.stamp f).light z) : (k.stamp f).haze i z = 1 :=
  g.enlarge h (g.target_true ..) (by karith) (by karith) (by karith) (by karith)

theorem haze_mark {i} (h : 0 < (k.stamp f).mark i z) : (k.stamp f).haze i z = 1 :=
  g.enlarge h le_rfl (by karith) (by karith) (by karith) (by karith)

theorem flag_mark {i} (h : 0 < (k.stamp f).mark i z) : (k.stamp f).flag z = 1 :=
  g.enlarge h (g.target_false ..) (by karith) (by karith) (by karith) (by karith)

theorem mark_light (i) (h : 0 < (k.stamp f).light z) : (k.stamp f).mark i z = 1 :=
  g.enlarge h (g.target_true ..) (by karith) (by karith) (by karith) (by karith)

theorem visible_light (h : 0 < (k.stamp f).light z) : (k.stamp f).Visible z :=
  Or.inl ⟨true, (g.haze_light true h).symm ▸ one_pos⟩

theorem labeled (h : (k.stamp f).Visible z) : k.label (k.plane z) = 1 := by
  have : ∃ i, 0 < (k.stamp f).haze i z := h.elim id (fun v => ⟨false, v⟩)
  obtain ⟨i, hi⟩ := this
  exact g.enlarge hi (g.target_false ..) (by karith) (by karith) (by karith) (by karith)

theorem check (h : (k.stamp f).Check z) : (k.stamp f).ink z = 1 := by
  have l : 0 < k.label (k.plane z) := by
    rcases h with h|⟨j, h⟩
    · exact (g.labeled h).symm ▸ one_pos
    · exact pos_of_mul_pos_left ((by karith : (0:K) < 1 / 10).trans h)
        (mul_icc (step_range _) (step_range _)).1
  exact g.enlarge l le_rfl (by karith) (by karith) (by karith) (by karith)

theorem reach (h : 0 < (k.stamp f).ink z) : |z.2| ≤ 4 :=
  (g.travel (g.yaw_pos h le_rfl)).2

lemma power {x} (p : 0 < k.drum.beat x) : k.drum.power x = 1 :=
  g.enlarge_strip p le_rfl (by karith) (by karith)

lemma peak (p : 0 < (k.stamp f).shine z.1)
    (h : k.target true (k.plane z).1 ≤ k.yaw (k.plane z).1 z.2) :
    (k.stamp f).canvas z = 1 :=
  (g.level_wash (by simpa only [sub_self, zero_mul, sub_zero])).trans
    (g.enlarge_strip p (by karith) (by karith) (by karith))

lemma canvas {l} (p : 0 < (k.stamp f).shine l) (ht : |t| ≤ k.w.Δ) :
    (k.stamp f).canvas (l,t) = 1 :=
  g.peak p ((g.target_bounds ..).2.trans (g.hinge_clearance ht))

lemma clock_mono : Monotone k.clock := fun _ _ h =>
  div_le_div_of_nonneg_right (by karith [h]) g.delta.le

lemma plus (p : 0 < (k.stamp f).plus z ∨ (k.stamp f).hinge z < 1) : z.2 ≤ k.w.Δ := by
  change 0 < step (2 - k.clock z.2) ∨ step (k.clock z.2) < 1 at p
  by_contra! h
  have : 2 ≤ k.clock z.2 := (le_div_iff₀ g.delta).mpr (by karith [h, g.delta])
  rcases p with p|p
  · exact this.not_gt (sub_pos.mp (step_active p.ne'))
  · exact p.ne (step_one (by karith [this]))

lemma minus (p : 0 < (k.stamp f).minus z ∨ 0 < (k.stamp f).hinge z) :
    -k.w.Δ ≤ z.2 := by
  change 0 < step (1 + k.clock z.2) ∨ 0 < step (k.clock z.2) at p
  by_contra! h
  have : k.clock z.2 ≤ -1 := (div_le_iff₀ g.delta).mpr (by karith [h, g.delta])
  rcases p with p|p <;> karith [step_active p.ne', this]

theorem aperture (f) {p : ℝ} (hp : 0 ≤ p) :
    (k.stamp f).shot.Aperture p where
  ink _ := g.wash_range ..
  stretch _ _ h := g.stretch h (by karith)
  extend h := g.check (f := f) (.inl (g.visible_light h))
  extent h :=
    ((Price.ofNat 4).of_abs_le ((g.reach (f := f) (positive h)).trans (le_abs_self _))).mono
      (neg_nonpos.mpr hp)
  shine _ := g.strip_range ..
  canvas _ := g.wash_range ..
  hinge _ := step_range _
  light h := g.enlarge h le_rfl (by karith) (by karith) (by karith) (by karith)
  between _ _ _ _ h h' := g.between h h'
  switch := by
    intro l h
    change 0 < (k.stamp f).shine l at h
    refine ⟨0,k.w.Δ, g.canvas h (by rw [abs_zero]; exact g.delta.le),
      g.canvas h (abs_of_pos g.delta).le, ?_, ?_⟩
    · change K.smoothTransition (4 * 0 / _) = _
      rw [mul_zero, zero_div, K.smoothTransition.zero]
    · apply step_one
      change 1 ≤ 4*k.w.Δ/k.w.Δ
      exact (le_div_iff₀ g.delta).mpr (by karith [g.delta])
  mono _ := step_mono.comp g.clock_mono
  plus _ := step_range _
  minus _ := step_range _
  antitone _ _ _ h := step_mono (sub_le_sub_left (g.clock_mono h) _)
  monotone _ _ _ h := step_mono (add_le_add le_rfl (g.clock_mono h))
  guard_plus := by
    intro z _ _ h
    have : k.clock z.2 < 1 := lt_of_not_ge fun e => h (step_one e)
    exact step_one (show 1 ≤ 2 - k.clock z.2 by karith [this])
  guard_minus := by
    intro z _ _ h
    have : 0 < k.clock z.2 := step_active h
    exact step_one (show 1 ≤ 1 + k.clock z.2 by karith [this])

end Good

/-! ## Tagging through turns -/

section
omit [Request] [Design] [Block]

lemma pane_one (z : K) :
    ∃ y, Turn (z-y) ∧ ∃ j, pane j y = 1 := by
  obtain ⟨n,h,r⟩ := IntK.exists_nearest (z / (2*K.pi))
  have pos : 0 < 2*K.pi := by karith [K.pi_pos]
  let y := z - n * (2*K.pi)
  refine ⟨y, ?_, ?_⟩
  · rwa [Turn, sub_sub_cancel, mul_div_cancel_right₀ _ pos.ne']
  have ry : |y| ≤ K.pi := by
    rw [div_sub' pos.ne', abs_div, abs_of_pos pos, div_le_iff₀ pos] at r
    rw [mul_comm _ n] at r
    exact r.trans (by karith)
  have pick (j) (a : |y-center j| ≤ 2) : pane j y = 1 := by
    rw [pane, step_one, step_one, one_mul]
    · karith [(abs_le.mp a).2]
    · karith [(abs_le.mp a).1]
  rcases le_total y 0 with l|l
  · refine ⟨0, pick _ (show |y- -(3/2)| ≤ _ from abs_le.mpr ⟨?_,?_⟩)⟩
    · karith [pi_bounds.2, (abs_le.mp ry).1]
    · karith [l]
  · refine ⟨1, pick _ (show |y-3/2| ≤ _ from abs_le.mpr ⟨?_,?_⟩)⟩
    · karith [l]
    · karith [pi_bounds.2, (abs_le.mp ry).2]

lemma pane_active {j : Branch} {z : K} (p : pane j z ≠ 0) : |z-center j| ≤ 3 :=
  have a := step_active (left_ne_zero_of_mul p)
  have b := step_active (right_ne_zero_of_mul p)
  abs_le.mpr ⟨by karith [a], by karith [b]⟩

lemma pane_unique {j : Branch} {z y : K} (p : pane j z ≠ 0) (q : pane j y ≠ 0)
    (h : Turn (z-y)) : z = y := by
  have pos : 0 < 2*K.pi := by karith [K.pi_pos]
  unfold Turn at h
  have small : |(z-y)/(2*K.pi)| < 1 := by
    rw [abs_div, abs_of_pos pos, div_lt_iff₀ pos]
    have q := pane_active q
    rw [abs_sub_comm] at q
    exact (abs_sub_le _ (center j) _).trans_lt (by karith [pi_bounds.1, pane_active p, q])
  have : (z-y)/(2*K.pi) = 0 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with l|l
    · karith [h.add_one_le .zero l, (abs_lt.mp small).1]
    · karith [IntK.zero.add_one_le h l, (abs_lt.mp small).2]
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp this).resolve_right pos.ne')

end

variable {k : Kit K} {f : Half K}

lemma pane_nonzero {j z} (h : 1/10 < (k.stamp f).win.tag j z) :
    pane j (z.1 0) ≠ 0 :=
  right_ne_zero_of_mul ((by karith : (0:K) < 1/10).trans h).ne'

lemma bounded {z} (h : (k.stamp f).win.Tagged z) : |z.1 0| ≤ 5 := by
  obtain ⟨j,h⟩ := h
  have a := pane_active (pane_nonzero h)
  have c : |center j| ≤ (2:K) := by
    unfold center; split <;> apply abs_le.mpr <;> constructor <;> karith
  rw [← sub_add_cancel (z.1 0) (center j)]
  exact (abs_add_le ..).trans (by karith [a,c])

lemma echo {z y} (h : k.plane z = k.plane y) : (k.stamp f).Echo z y :=
  have same i : k.paint i z = k.paint i y := congrArg (k.dye i) h
  have alt i t : k.paint i (z.1, t) = k.paint i (y.1, t) :=
    congrArg (fun p : K × K => k.dye i (p.1,t)) h
  ⟨congrArg (fun p : K × K => p.2) h, alt .light, same .flag, fun i => same (.haze i),
    fun i => same (.mark i), alt .ink, alt .shine _, same .canvas,
    same .hinge, alt .plus, alt .minus⟩

end Kit

/-! ## Depth estimates and the alternating color -/

open Strip

/-- The depth striations. -/
structure Slatted (h : Hall K) (w : D.Dial K) (k : Crop)
    (t : Tape K) : Prop extends Bounds h w where
  good : t.Good
  width : t.width = w.Δ^6
  step : t.step = K.smoothTransition
  lower : t.low = Wheel.cutoff h w k
  upper : t.high = Wheel.endcut h w

namespace Slatted
variable {h : Hall K} {w : D.Dial K} {k : Crop} {t : Tape K}
variable (p : Slatted h w k t) {x c : K} {i : Bool}
include p

lemma width_le : t.width ≤ w.Δ^2 := by
  rw [p.width]
  exact pow_le_pow_of_le_one p.delta.le (by karith [p.tiny]) (by decide)

lemma tiny_width : 10^6 * t.width ≤ w.Δ := by
  karith [p.width_le, p.tiny*p.delta, p.delta]

lemma low : 0.9965 * w.a ≤ t.low := p.lower.symm ▸ le_max_left ..

/-- Close enough for covering or painting. -/
structure Close (x c : K) : Prop where
  left : 0.99999*c ≤ x
  right : x ≤ 1.00001*c
  error : c ≤ 2 → |x-c| ≤ 0.1*w.Δ

lemma close (hc : 0 < c) (e : |100*(x-c)| ≤ 49*t.width*c) :
    Close (w := w) x c := by
  obtain ⟨a, b⟩ := abs_le.mp e
  have small : t.width ≤ 1e-7 := by karith [p.tiny_width, p.tiny]
  refine ⟨by karith [a, small*hc, hc], by karith [b, small*hc, hc], ?_⟩
  intro h
  exact abs_le.mpr ⟨by karith [a, p.good.pos*h, p.tiny_width, p.delta],
    by karith [b, p.good.pos*h, p.tiny_width, p.delta]⟩

/-- Even the widest strip guard keeps depth in bounds. -/
lemma height (g : t.Guard 49 i x c) :
    x ∈ Set.Ioc 0 (tip h) ∧ -4.1 ≤ depth h w x ∧ 0.99 * limit h w k ≤ x := by
  have pos := p.good.post_pos g.1
  have e := p.close pos g.2.2.le
  obtain ⟨low, high⟩ := p.good.bound g.1 g.2.1
  have cut : limit h w k ≤ t.low := p.lower.symm ▸ le_max_right ..
  rw [p.upper, Wheel.endcut] at high
  have up := (abs_le.mp (e.error (by karith [high,p.tip_range.2,p.delta]))).2
  refine ⟨⟨by karith [e.left, pos], by karith [high, up, p.delta]⟩, le_min ?_ ?_,
    by karith [e.left, low, cut, pos]⟩
  · have : 0.9959 ≤ x/w.a := (le_div_iff₀ p.a).mpr (by karith [e.left, p.low, p.a, low])
    karith [this]
  · have : 46 ≤ (tip h - x)/w.Δ := (le_div_iff₀ p.delta).mpr (by karith [high, up, p.delta])
    karith [this]

/-- Conversely, any such required depth (under these slightly
stronger bounds) has a post with duty and bright beat. -/
lemma alternation (hx : -3 ≤ depth h w x) (l : 2 * limit h w k ≤ x) :
    ∃ i, t.shade 26 i x = 1 := by
  obtain ⟨a,b⟩ := le_min_iff.mp hx
  have lo : 0.997 * w.a ≤ x := (le_div_iff₀ p.a).mp (by karith [a])
  have hi : 47 * w.Δ ≤ tip h - x := (le_div_iff₀ p.delta).mp (by karith [b])
  have pos : 0 < x := by karith [lo, p.a]
  obtain ⟨i,c,hc,d⟩ := p.good.cover pos
  have cp := p.good.post_pos hc
  have e := p.close cp (d.trans (by karith [p.good.pos*cp]))
  have below : t.low < c := by
    rw [p.lower]
    exact max_lt (by karith [lo, p.a, e.right]) (by karith [l, e.right, cp])
  have above : c < t.high := by
    rw [p.upper, Wheel.endcut]
    have two : c ≤ 2 := by karith [e.left, hi, p.delta, p.tip_range.2]
    karith [(abs_le.mp (e.error two)).1, hi, p.delta]
  have g : t.Guard 25.5 i x c :=
    ⟨hc, p.good.core hc ⟨below,above⟩, d.trans_lt (by karith [p.good.pos*cp])⟩
  exact ⟨i, ((g.mono p.good (by karith)).shade p.good _).trans
    (g.taper_one p.good le_rfl (by karith))⟩

/-- Lip bound in units of the post width. -/
lemma shade_lip {y} (g : t.Guard 26 i x c) :
    t.width*c * |t.shade 26 i x - t.shade 26 i y| ≤ 10^6 * |x-y| := by
  have cp := p.good.post_pos g.1
  have wp := mul_pos p.good.pos cp
  by_cases b : |100*(y-c)| < 49*t.width*c
  · have ay : t.Guard 49 i y c := ⟨g.1, g.2.1, b⟩
    have ax : t.Guard 49 i x c := g.mono p.good (by karith)
    let X := t.coord x c
    let Y := t.coord y c
    have lip : |t.shade 26 i x - t.shade 26 i y| ≤ 10000 * |X-Y| := by
      rw [ax.shade p.good, ay.shade p.good, Tape.taper, Tape.taper, p.step]
      refine (K.smoothTransition.lip ..).trans ?_
      rw [sub_sub_sub_cancel_left, abs_sub_comm, sq_sub_sq, abs_mul]
      have s : |X+Y| ≤ 100 :=
        (abs_add_le ..).trans ((add_le_add (ax.coord p.good).le (ay.coord p.good).le).trans
          (by karith))
      change 100 * (|X+Y| * |X-Y|) ≤ _
      karith [s*abs_nonneg (X-Y)]
    have eq : t.width*c * (X-Y) = 100*(x-y) := by
      rw [mul_sub]; unfold X Y Tape.coord
      rw [mul_div_cancel₀ _ wp.ne', mul_div_cancel₀ _ wp.ne']
      karith
    have v := congrArg abs eq
    rw [abs_mul, abs_of_pos wp, abs_mul, abs_of_pos (by karith : (0:K)<100)] at v
    karith [wp*lip, v]
  refine (mul_le_of_le_one_right wp.le ?_).trans ?_
  · obtain ⟨xl,xh⟩ := p.good.range 26 i x
    obtain ⟨yl,yh⟩ := p.good.range 26 i y
    exact abs_le.mpr ⟨by karith [xl,yh], by karith [yl,xh]⟩
  · have u := g.2.2
    rw [abs_mul, abs_of_pos (by karith : (0:K)<100)] at b u
    have s := abs_sub_le y x c
    rw [abs_sub_comm y x] at s
    karith [le_of_not_gt b, u, s, wp]

lemma beat_lip_of {y} (hx : t.shade 26 i x ≠ 0) :
    w.a * w.Δ ^ 7 * |t.shade 26 i x - t.shade 26 i y| ≤ |x-y| := by
  obtain ⟨c,g⟩ := p.good.active (by karith) hx
  have lip := p.shade_lip (y := y) g
  have l := (p.good.bound g.1 g.2.1).1
  have rate : 10^6*w.Δ*w.a ≤ c := by karith [l, p.low, p.tiny*p.a, p.a]
  rw [p.width] at lip
  have d : 0 < w.Δ ^ 6 := pow_pos p.delta _
  karith [lip, d*rate*abs_nonneg (t.shade 26 i x - t.shade 26 i y)]

lemma beat_lip (i x y) :
    w.a * w.Δ ^ 7 * |t.shade 26 i x - t.shade 26 i y| ≤ |x-y| := by
  by_cases hx : t.shade 26 i x = 0
  · by_cases hy : t.shade 26 i y = 0
    · rw [hx,hy,sub_self,abs_zero,mul_zero]
      exact abs_nonneg _
    rw [abs_sub_comm, abs_sub_comm x y]
    exact p.beat_lip_of hy
  exact p.beat_lip_of hx

end Slatted

end

section
variable [Zoom] [Spindle]

/-- Reading the beat from the shelves. -/
lemma timing {p : Ticket} {c : Crop}
    (s : Slatted p.hall p.slip.dial c ((Spindle.wheel p.print).tape c))
    (t : (Spindle.wheel p.print).Tapes (Spindle.wheelRaw p.print)) :
    Timing p.hall p.slip.dial c (fun j => (kit p c j).drum) where
  beat m x h l := by
    obtain ⟨i,g⟩ := s.alternation h l
    refine ⟨i, ?_⟩
    change ((Spindle.wheel p.print).tape c).shade 26 (shade (color m i)) x = 1
    rwa [shade_color]
  beat_lifts j :=
    ⟨_, models_strip (p := p) c j t (.ofNat 26) ⟨by karith, by karith⟩⟩
  beat_lip j := s.beat_lip (shade j)

end

/-! ## Symmetry of the convention for mouth distances -/

namespace Kit
variable [Zoom]
omit [Request] [Design] [Forecast] [Block]

private lemma symmetric (b : Ann K) (m : Model) (e : Bool) (r : K) :
    let k := m.leg e
    let y := b.a * (k.hinge + Wing.sign e * r)
    min (y - b.a * k.lo b) (b.a * k.hi b - y) =
      min (b.a * (spanOf m b false + r)) (b.a * (spanOf m b true - r)) := by
  cases m <;> cases e <;>
    simp only [Model.leg, Leg.lo, Leg.hi, Leg.hinge, Wing.sign, spanOf, Bool.false_eq_true,
      ↓reduceIte, show Pigment.pi = K.pi from rfl]
  all_goals first | (congr 1 <;> karith) | (rw [min_comm]; congr 1 <;> karith)

lemma margin (k : Kit K) (e : Bool) (p : Table K) (z : Coord K) :
    (Table.view k.h k.m p e (scaleTime k.h k.gain z)).margin k.h.ann =
      k.yaw (k.plane z).1 z.2 :=
  symmetric _ _ e _

end Kit

/-! ## Invariance when changing the crop, on a shared post -/

section
variable [Zoom]

omit [Forecast] in
lemma Kit.dye_congr {k k' : Kit K} {x : K}
    (hh : k.h = k'.h) (hw : k.w = k'.w) (hm : k.m = k'.m)
    (hs : ∀ r, k.strip r x = k'.strip r x)
    (hg : k.gain x = k'.gain x) (i t) :
    k.dye i (x,t) = k'.dye i (x,t) := by
  have w s r b : k.wash s r b x t = k'.wash s r b x t := by
    unfold Kit.wash Kit.gate Kit.target Kit.yaw Kit.west Kit.east Kit.span
    rw [hs,hh,hw,hm,hg]
  cases i with
  | radial | shine => exact hs _
  | hinge | plus | minus =>
    simp only [Kit.dye, Kit.clock, hw]
  | _ => exact w ..

variable [Spindle]

lemma same {a b : Take} {x c}
    (h : a.Same b)
    (A : (wheel a.b).Shelves a.b.hall a.b.slip.dial)
    (B : (wheel b.b).Shelves b.b.hall b.b.slip.dial)
    (ga : spindleGuard a 44 x c) (gb : spindleGuard b 44 x c)
    (hg : spindleGain a x = spindleGain b x) (i t) :
    (pattern a).dye i (x,t) = (pattern b).dye i (x,t) := by
  have hh := congrArg Ticket.hall h.ticket
  have hw := congrArg (fun t : Ticket => t.slip.dial) h.ticket
  refine Kit.dye_congr hh hw (congrArg model h.color) ?_ hg i t
  intro r
  unfold spindleGuard tape at ga gb
  refine ((ga.mono (A.good _) (by karith)).shade (A.good _) _).trans ?_
  refine Eq.trans ?_ ((gb.mono (B.good _) (by karith)).shade (B.good _) _).symm
  unfold Strip.Tape.taper Strip.Tape.coord
  change a.b.slip.dial = b.b.slip.dial at hw
  rw [A.step, B.step, A.width, B.width, hw]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Tailor
