module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Keeper.Entry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Teller
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Ramp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.PoleLiteracy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Buoy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heel.RangeUntwist

/-!
# Implementing the bridge sleeves

1. Sample formulas at poses.
2. Passing to Cartesian coordinates.
3. Rendering.
4. Delivering the fields: verification of the contract in `Entry`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Keeper

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped ZoomCalc.KLinear

open Ultra ZoomCalc Silo Stage
open Zinc (p)
open Room (Pin)

/-!
# Weaving the bridge sleeve: the pose formulas

Each sample consists of the data at a pose that make it into
the sleeve. They mustn't depend on which pose over a point we
use (deck shifts; switching charts on the bridge). These formulas
are the same in the zoom and in the raw renderer. We take data
from both edges and also use:

* the run: needed for determining both the gate and the patch of
  a possible exposure;
* a cutoff to allow continuation all over. This fades data near
  the boundaries of the pose slab and also as we approach the
  equator in a mating chart, where the two charts on that track
  wouldn't agree.

These data and their continuation suffice to describe both depth
fields as well as the sleeve including the glimpse: the remaining
normal field is a derived quantity from the top depth.
-/

section

/-! ## The formulas -/

section

/-- Sample at one pose. The first three fields are geometric
label, absolute lap, and latitude (towards the pole). -/
structure Sample (A : Type) where
  label : A
  lap : A
  lat : A
  gate : A
  D : Bool → A
  E : Bool → A
  gamma : A
  grain : A

inductive FieldTag
  | depth (top : Bool)
  | retreat (top : Bool)
  | val (wide : Bool)
  | eye

variable {A : Type} [Field A] [LinearOrder A]

/-- What to display in absence of any sample. -/
def FieldTag.default : FieldTag → A
  | .depth _ => 0
  | .retreat _ => 1
  | .val _ => -70
  | .eye => 0

namespace Sample

variable (k : Sample A) (i : Track)

def clip (x : A) := min 1 (max 0 x)

/-- Cutoff near the slab boundary and (on mates) by the equator.
Here and in `eye` use integer coefficients after scaling. -/
def shade :=
  clip (min (min (10000*k.label - 604) (2516 - 10000*k.label))
    (min (12486 - 10000*k.lap) (if i = 0 then 1 else 10*k.lat - 1)))

def cost (top w : Bool) :=
  if i ≠ 0 ∧ w = true then k.gamma else k.E top

def val (w : Bool) :=
  min 30 (max (-70) (min (min
    (k.D true / k.cost i true w - 50)
    (k.D false / k.cost i false w - 50)) (k.gate - 80)))

def window :=
  clip (min (64 - 100*k.lat) (if i = 0 then 1 else 1000*k.lat - 478))

def eye :=
  min (k.window i) (clip (2 - |k.D true| / k.grain ^ 20))

def flag : FieldTag → A
  | .depth top => k.D top
  | .retreat top => k.E top
  | .val w => k.val i w
  | .eye => k.eye i

/-- Interpolate between display and default. -/
def showAt (t : FieldTag) : A :=
  k.shade i * k.flag i t + (1 - k.shade i) * t.default

end Sample

/-- Sleeve ingredients. -/
structure Scene (A : Type) where
  hall : Hall A
  run : Bool → Q A → Q A
  rail : A → A
  gauge : Gauge A

def towards (i : Track) (e : Bool) (x : A) :=
  if i = 0 then |x| else Wing.sign e * x

def Scene.sample [Request] [Design] [Block] (c : Scene A) (grain start : A)
    (i : Track) (e : Bool) (q : Q A) : Sample A where
  label := q 2
  lap := |start + q 3|
  lat := towards i e (c.run e q 3)
  gate := gateWith i c.hall c.rail e (c.run e q)
  D top := if top then c.gauge.roof q else c.gauge.bottom q
  E top := if top then c.gauge.roofPay q else c.gauge.bottomPay q
  gamma := c.hall.d ^ s 272
  grain := grain

end

/-! ## Straight through the poses -/

variable [Request] [Design] [Forecast] [Block] [Zoom] [Grain]

def Scene.here (c : Scene K) (i : Track) :=
  c.sample p (K.real (plate i).start) i

variable [Tube]
variable (i : Track) (b : Brochure) (e : Bool) (v : K) (q : Q K)

def scene : Scene K where
  hall := b.hall
  run u := run i b u v
  rail := rail b
  gauge := gauge i b v

def seat : Sample K :=
  (scene i b v).here i e q

lemma seat_D (top) : (seat i b e v q).D top = edgeD i b top v q := by cases top <;> rfl

lemma seat_E (top) : (seat i b e v q).E top = edgeE i b top v q := by cases top <;> rfl

lemma seat_val (w) : (seat i b e v q).val i w = score i b e v q w := rfl

lemma seat_eye :
    (seat i b e v q).eye i = min
      (Sample.clip (min (64 - 100 * towards i e (run i b e v q 3))
        (if i = 0 then 1 else 1000 * towards i e (run i b e v q 3) - 478)))
      (light (topD i b v q)) := rfl

lemma seat_shade :
    (seat i b e v q).shade i =
    Sample.clip (min (min (10000 * q 2 - 604) (2516 - 10000 * q 2))
      (min (12486 - 10000 * |K.real (plate i).start + q 3|)
        (if i = 0 then 1 else 10 * towards i e (run i b e v q 3) - 1))) := rfl

/-! ## Shade is one on inner slab -/

/-- A larger core; on this slab there is no change in any display. -/
structure Clear : Prop where
  slab : q ∈ (plate i).slab 0.0008
  side : i ≠ 0 → 0.2 ≤ Wing.sign e * run i b e v q 3

variable {i b e v q}

omit [Block] in
lemma Core.clear (h : Core i b e v q) : Clear i b e v q :=
  ⟨Plate.slab_mono (by norm_num) h.slab,
    fun hi => le_trans (by norm_num) (h.side hi)⟩

lemma Clear.shade (h : Clear i b e v q) :
    (seat i b e v q).shade i = 1 := by
  rw [seat_shade]
  split
  · klinear (expand := [Plate.slab, Sample.clip]) [h.slab]
  · rename_i hi; rw [towards, ite_eq_right hi]
    klinear (expand := [Plate.slab, Sample.clip]) [h.slab, h.side hi]

lemma Clear.showAt (h : Clear i b e v q) (t) :
    (seat i b e v q).showAt i t = (seat i b e v q).flag i t := by
  simp only [Sample.showAt, h.shade, sub_self, zero_mul, add_zero, one_mul]

lemma shade_ne_zero (h : (seat i b e v q).shade i ≠ 0) :
    q ∈ (plate i).slab 0.0004 ∧ (i ≠ 0 → 0.1 ≤ Wing.sign e * run i b e v q 3) := by
  rw [seat_shade] at h
  constructor
  · klinear (expand := [Plate.slab, Sample.clip]) [h]
  · intro hi
    rw [ite_eq_right hi, towards, ite_eq_right hi] at h
    klinear (expand := [Sample.clip]) [h]

/-! ## Ranges, bounds and recovery -/

omit [Request] [Design] [Forecast] [Block] [Grain] [Tube] in
private lemma abs_sign (e : Bool) (y : K) : |Wing.sign e * y| = |y| := by
  cases e <;> simp [Wing.sign]

lemma seat_light
    (hl : |run i b e v q 3| ≤ 0.62)
    (hm : i ≠ 0 → 0.48 ≤ Wing.sign e * run i b e v q 3) :
    (seat i b e v q).eye i = light (topD i b v q) := by
  apply (seat_eye ..).trans
  apply min_eq_right
  apply le_trans (light_bounds _).2
  rw [towards]
  split
  · klinear (expand := [Sample.clip]) [hl]
  · rename_i hi
    klinear (expand := [Sample.clip]) [hl, hm hi, abs_sign e (run i b e v q 3)]

lemma seat_eye_bounds :
    (seat i b e v q).eye i ∈ Set.Icc 0 1 := by
  rw [seat_eye]
  klinear (expand := [Sample.clip]) [light_bounds (topD i b v q)]

lemma seat_eye_pos (h : 0 < (seat i b e v q).eye i) :
    |run i b e v q 3| ≤ 0.64 ∧
      (i ≠ 0 → 0.478 ≤ Wing.sign e * run i b e v q 3) ∧
      |topD i b v q| ≤ 2 * p ^ 20 := by
  rw [seat_eye, lt_min_iff] at h
  refine ⟨?_, ?_, light_pos h.2⟩
  · rw [towards] at h
    split at h
    · klinear (expand := [Sample.clip]) [h.1]
    · klinear (expand := [Sample.clip]) [h.1, abs_sign e (run i b e v q 3)]
  · intro hi
    rw [ite_eq_right hi, towards, ite_eq_right hi] at h
    klinear (expand := [Sample.clip]) [h.1]

/-! ## A season's use -/

/-- Budget before recovering the radial coordinate. -/
def fare (b : Brochure) := b.slip.x * c 98

/-- Higher budget to finance recovery as well, and the raw step to
be used for a derivative. -/
def pinch (b : Brochure) := b.slip.x * c 99

def step (p : Print) := p.year.X⁻¹ ^ c 99

/-- Data of one day, for a track. -/
structure Evening (dw : ℝ) (μ : K) (w : ℝ) (i : Track) (b : Brochure) : Prop where
  season : Aeon.Season dw μ b
  locale : Locale b
  glows : Lantern.Glows (stick i) b w
  cost : Lantern.fee w ≤ fare b
  follows : Follows (stick i) b
  rail : ModelsOn (rail b) (Arch.coreRaw b.print.card) Arch.curbY
  link : b.hall.Link b.print.hall
  date : b.slip.toAlmanac.Link b.print.year

namespace Evening

variable {dw w : ℝ} {μ : K} (h : Evening dw μ w i b)
include h

omit [Request] [Design] [Forecast] [Block] [Grain] [Tube] h in
private lemma mix_pos {c x : K} (hc : c ∈ Set.Icc 0 1) (hx : 0 < x) :
    0 < c * x + (1 - c) * 1 := by
  rcases hc.2.eq_or_lt with rfl|lt
  · simpa
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hc.1 hx.le)
      (mul_pos (sub_pos.mpr lt) zero_lt_one)

lemma display_pos (top) :
    0 < (seat i b e v q).showAt i (.retreat top) := by
  apply mix_pos
  · unfold Sample.shade; klinear (expand := [Sample.clip]) []
  · rw [Sample.flag, seat_E]; exact h.season.edge_pos ..

section
open scoped Buoy

variable [GenericTheory] (u : q ∈ (plate i).slab 0)
include u

lemma core_value {j} (l : -70 < score i b e v q j) :
    Core i b e v q ∧ board.viable i (q 2) ∧ 10 ≤ gate i b e v q :=
  let vi := viable_score h.season h.locale.tiny l
  let gt := (score_gate l).le
  ⟨Core.gate h.locale u vi (le_trans (by norm_num) gt), vi, gt⟩

lemma core_eye (l : 0 < (seat i b e v q).eye i) :
    Core i b e v q ∧ board.viable i (q 2) := by
  obtain ⟨lat, side, top⟩ := seat_eye_pos l
  have vi := viable_top h.season h.locale.tiny
    (top.trans (by buoy h.locale.tiny))
  exact ⟨Core.mk_viable h.locale u vi (lat.trans_lt (by norm_num))
    (fun hi => le_trans (by norm_num) (side hi)), vi⟩

lemma display_val (j) :
    (seat i b e v q).showAt i (.val j) = score i b e v q j := by
  rcases (score_bounds i b e v q j).1.eq_or_lt with eq|lt
  · rw [Sample.showAt, Sample.flag, seat_val, ← eq, FieldTag.default]
    ring
  rw [(h.core_value u lt).1.clear.showAt, Sample.flag, seat_val]

lemma display_eye :
    (seat i b e v q).showAt i .eye = (seat i b e v q).eye i := by
  rcases (seat_eye_bounds (e := e) (b := b) (v := v) (q := q) (i := i)).1.eq_or_lt with eq|lt
  · rw [Sample.showAt, Sample.flag, ← eq, FieldTag.default]
    ring
  rw [(h.core_eye u lt).1.clear.showAt, Sample.flag]

end

/-- Both budgets suffice; the latter can afford the radial
magnification as well. -/
lemma funds :
    feeSpace dw ≤ fare b ∧ 0 < fare b ∧ fare b ≤ pinch b ∧
    fare b + Room.Zones.Wage.sp dw ≤ pinch b := by
  unfold fare pinch feeSpace
  have base : dw * s 790 ≤ b.slip.x := by eprice [h.season.card.x_base, b.slip.pos]
  refine ⟨?_, ?_, ?_, ?_⟩
  · eprice [base, h.season.dw_nn]
  · eprice [b.slip.pos]
  · eprice [b.slip.pos]
  · have r : Room.Zones.Wage.sp dw ≤ b.slip.x := by
      unfold Room.Zones.Wage.sp; eprice [base, h.season.dw_nn]
    exact le_trans (add_le_add le_rfl r) (by eprice [b.slip.pos])

lemma read_step :
    ∃ σ : K, Reads σ (step b.print) ∧ ExactPrice (pinch b) σ := by
  have ex := h.season.card.X
  have nx : b.slip.X ≠ 0 := ex.symm ▸ (mon_pos _).ne'
  refine ⟨_, (h.date.X.inv nx).pow _, ?_⟩
  rw [ex, pinch, mul_comm]
  rw [mon_neg, inv_inv]; exact (ExactPrice.mon _).pow _

end Evening

section

variable [Aperture] [Vista] [Bell]
variable [AlmanacTables] [Desk] [Calendar] {roof : Province} {a : Stagebill}

lemma evening (ha : a.OK roof) (g : Lantern.Glows (stick i) a.b (Lantern.cost a))
    (f : Follows (stick i) a.b) (l : Locale a.b)
    (y : Aeon.Season Calendar.dw Calendar.slow a.b) (m : Arch.Markers a) :
    Evening Calendar.dw Calendar.slow (Lantern.cost a) i a.b where
  season := y
  locale := l
  glows := g
  cost := by
    have r : Calendar.dw * s 650 ≤ a.b.slip.x := by
      eprice [y.card.x_base, y.dw_nn, a.b.slip.pos]
    unfold Lantern.fee Lantern.cost fare
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add r ha.width) (by norm_num))
      (by eprice [a.b.slip.pos])
  follows := f
  rail := m.hook
  link := ha.edition.link
  date := ha.edition.date

end

/-! ## Reading at a pose -/

def sceneK (p : Hy Print) (l : Ledger K) (i : Track) : Scene K where
  hall := (shadowCard p).hall
  run e := (Tube.fire p l (stick i) e).run
  rail := Arch.coreK (shadowCard p)
  gauge := gaugeK i (shadowCard p).year.width l.graze

def sceneRaw (p : Print) (l : Ledger ℝ) (i : Track) : Scene ℝ where
  hall := p.hall
  run e := (Tube.raw p l (stick i) e).run
  rail := Arch.coreRaw p.card
  gauge := gaugeRaw i p.year.width l.graze

lemma sceneK_eq [Aperture] [Vista] [Bell] [AlmanacTables] [Desk] [Calendar]
    {roof : Province} {a : Stagebill} (ha : a.OK roof) (i v) :
    sceneK a.b.print (a.b.ledger v) i = scene i a.b v := by
  unfold sceneK scene rail
  rw [ha.card, ← ha.hall]
  rfl

def Scene.hereRaw (d : Scene ℝ) (i : Track) :=
  d.sample Grain.p (plate i).start i

section

omit [Request] [Design] [Forecast] [Block] [Grain] [Tube]

namespace Sample

/-- Read a sample componentwise; also record the nonvanishing
denominators needed for its evaluation. -/
structure Link (k : Sample K) (r : Hy (Sample ℝ)) : Prop where
  label : Reads k.label r.label
  lap : Reads k.lap r.lap
  lat : Reads k.lat r.lat
  gate : Reads k.gate r.gate
  D (t) : Reads (k.D t) (r.D t)
  E (t) : Reads (k.E t) (r.E t)
  gamma : Reads k.gamma r.gamma
  grain : Reads k.grain r.grain
  retreat (t) : k.E t ≠ 0
  wide : k.gamma ≠ 0
  scale : k.grain ≠ 0

namespace Link

variable {k : Sample K} {r : Hy (Sample ℝ)} (h : k.Link r)
include h

lemma shade (i) : Reads (k.shade i) (r.shade i) := by
  refine Reads.one.min (Reads.zero.max ((Reads.min ?_ ?_).min (Reads.min ?_ ?_)))
  · exact ((Reads.ofNat _).mul h.label).sub (.ofNat _)
  · exact (Reads.ofNat _).sub ((Reads.ofNat _).mul h.label)
  · exact (Reads.ofNat _).sub ((Reads.ofNat _).mul h.lap)
  · split
    · exact Reads.one
    · exact ((Reads.ofNat _).mul h.lat).sub .one

lemma cost (i t w) :
    Reads (k.cost i t w) (r.cost i t w) ∧ k.cost i t w ≠ 0 := by
  unfold Sample.cost
  split
  · exact ⟨h.gamma, h.wide⟩
  · exact ⟨h.E _, h.retreat _⟩

lemma flag (i t) : Reads (k.flag i t) (r.flag i t) := by
  cases t with
  | depth => exact h.D _
  | retreat => exact h.E _
  | val w =>
    have frac (t) := ((h.D t).div (h.cost i t w).1 (h.cost i t w).2).sub (.ofNat 50)
    exact (Reads.ofNat _).min ((Reads.ofNat _).neg.max
      (((frac _).min (frac _)).min (h.gate.sub (.ofNat _))))
  | eye =>
    refine Reads.min (Reads.one.min (Reads.zero.max (Reads.min ?_ ?_)))
      (Reads.one.min (Reads.zero.max ((Reads.ofNat _).sub
        ((h.D _).abs.div (h.grain.pow _) (pow_ne_zero _ h.scale)))))
    · exact (Reads.ofNat _).sub ((Reads.ofNat _).mul h.lat)
    · split
      · exact Reads.one
      · exact ((Reads.ofNat _).mul h.lat).sub (.ofNat _)

end Link
end Sample

lemma FieldTag.default_reads (t : FieldTag) : Reads (t.default : K) (t.default) := by
  cases t
  · exact Reads.zero
  · exact Reads.one
  · exact (Reads.ofNat _).neg
  · exact Reads.zero

lemma Sample.Link.showAt {k : Sample K} {r : Hy (Sample ℝ)}
    (h : k.Link r) (i t) : Reads (k.showAt i t) (r.showAt i t) :=
  ((h.shade i).mul (h.flag i t)).add
    ((Reads.one.sub (h.shade i)).mul t.default_reads)

end

omit [Request] [Design] [Forecast] [Block] [Grain] [Tube] in
open OfScientific in
lemma sci_reads (m : ℕ) (b : Bool) (d : ℕ) :
    Reads (ofScientific m b d : K) (ofScientific m b d) := by
  have h := Reads.real (ofScientific m b d : ℚ)
  rw [map_ratCast] at h
  simpa only [Rat.cast_ofScientific] using h

namespace Evening

variable {dw w : ℝ} {μ : K} (h : Evening dw μ w i b)
variable {l : Hy (Ledger ℝ)} (hl : (b.ledger v).Link l)
include h

lemma gate {x : Q K} {x' : Hy (Q ℝ)} (hx : Reads x x') :
    Reads (gateWith i b.hall (Bridge.rail b) e x) (gateRaw i b.print.card e x') := by
  let y := Wing.sign e * x 3
  have hy := (sign_reads e).mul (hx.apply 3)
  have loc : max 0.32 (min 0.968 |y|) ∈ Arch.curbY := by
    klinear (expand := [Arch.curbY]) []
  have a : Reads (0.32:K) 0.32 := sci_reads ..
  have b₀ : Reads (0.968:K) 0.968 := sci_reads ..
  have c₀ : Reads (0.47:K) 0.47 := sci_reads ..
  have gr := (hx.apply 2).sub (h.rail loc (a.max (b₀.min hy.abs)))
  apply Reads.div _ (h.link.d.pow _) h.locale.tiny.stripe_pos.ne'
  split
  · exact gr
  · exact gr.min (hy.sub c₀)

include hl

lemma runs : Models (run i b e v) ((sceneRaw b.print l i).run e) :=
  (h.glows.render hl _).run

lemma sample {r : Hy (Q ℝ)} (hr : Reads q r) :
    (seat i b e v q).Link ((sceneRaw b.print l i).hereRaw i e r) := by
  have y := h.runs (e := e) hl trivial hr
  have g := h.season.gauge_link i h.date.width hl.graze
  constructor
  · exact hr.apply 2
  · exact ((Reads.real _).add (hr.apply 3)).abs
  · change Reads (towards ..) (towards ..)
    unfold towards
    split
    · exact (y.apply 3).abs
    · exact (sign_reads e).mul (y.apply 3)
  · exact h.gate y
  · rintro (_|_)
    · exact g.bottom trivial hr
    · exact g.roof trivial hr
  · rintro (_|_)
    · exact g.bottomPay trivial hr
    · exact g.roofPay trivial hr
  · exact h.link.d.pow _
  · exact Reads.real _
  · intro top
    rw [seat_E]
    exact (h.season.edge_pos ..).ne'
  · exact pow_ne_zero _ h.locale.tiny.d_pos.ne'
  · exact p_pos.ne'

end Evening

end

/-!
# Displaying samples as world fields

Two descents from overlapping posed images through Cartesian
coordinates: uniqueness on those images; holomorphic dependence
where called for (depth and retreat, on inner images). Outside the
images, just use the default values. Though we do not require
smoothness everywhere, or of all fields, it will be important that
extending by default values is done with a cutoff (`Sample.shade`)
so we can also render the whole prescription.
-/

section
open AxK

variable [Request] [Design] [Forecast] [Zoom] [Block] [Grain]

/-! ## The prescribed displays -/

namespace Scene

variable (c : Scene K) (i : Track)

/-- A seat over a world location: the mate charts are each
used only on a specific side; the bridge charts overlap. -/
structure Lease (x : Q K) (e : Bool) (q : Q K) : Prop where
  slab : q ∈ (plate i).slab 0
  side : i ≠ 0 → 0 < Wing.sign e * c.run e q 3
  cart : cart c.hall.s (c.run e q) = x

open Classical in
def world (t : FieldTag) (x : Q K) :=
  if h : ∃ e q, c.Lease i x e q then
    (c.here i h.choose h.choose_spec.choose).showAt i t
  else t.default

end Scene

variable [Tube]

abbrev Lease (i : Track) (b : Brochure) (v : K) :=
  (scene i b v).Lease i

def world (i : Track) (b : Brochure) (v : K) :=
  (scene i b v).world i

open Rotate

variable {i : Track} {b : Brochure} {v : K} {e : Bool} {q x : Q K}
variable {dw : ℝ} {μ : K} {w : ℝ}

lemma lease_iff : Lease i b v x e q ↔
    q ∈ (plate i).slab 0 ∧
    (i ≠ 0 → 0 < Wing.sign e * run i b e v q 3) ∧
    cart b.hall.s (run i b e v q) = x :=
  ⟨fun a => ⟨a.slab,a.side,a.cart⟩, fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

lemma Lease.pin (a : Lease i b v x e q) : Bridge.pin i b e v q = (v,x) :=
  Prod.ext rfl a.cart

lemma Clear.lease (a : Clear i b e v q) : Lease i b v (pin i b e v q).2 e q :=
  ⟨Plate.slab_mono (by norm_num) a.slab, fun hi => lt_of_lt_of_le (by norm_num) (a.side hi), rfl⟩

/-! ## Symmetries -/

section

omit [Block] [Grain] [Tube]

lemma tick_az {u t} (h : Wallet.Tick b v u t) : Sym.Az b v u t 0 where
  nom _ _ := by rw [Iso.pos_az_shift, Iso.m_az, Iso.azMat_zero, Matrix.transpose_one,
    mul_one, one_mul, h.nom]
  x := by simpa using h.x
  ζ := by simpa using h.ζ
  a := by simpa using h.a

lemma still_az (h : Wallet.Still b) (z) : Sym.Az b v v 0 z where
  nom x _ := by rw [Iso.pos_az_rot, Iso.m_az, Iso.azMat_eq_rotM, (h.toric v x).axial]
  x := by rw [h.blank]; intros; rfl
  ζ := by rw [h.blank]; intros; rfl
  a := by rw [h.blank]; intros; rfl

lemma still_rev (h : Wallet.Still b) : Sym.Rev b v v where
  nom x _ := by
    rw [Iso.pos_rev, Iso.m_rev, show Matrix.transpose revM = revM by simp [revM]]
    exact h.rev v x
  left := h.blank _
  right := h.blank _

omit [Request] [Design] [Forecast]

private lemma pos_inj (f : Iso) : Function.Injective f.pos :=
  (Function.LeftInverse.injective (f.pos_symm_pos))

lemma cart_az [AxK.Theory] (r t z q) :
    cart r (shift t z q) = (Iso.az t z).pos (cart r q) := by
  rw [Iso.pos_az_eq, cart, cart, ← polar_shiftZ, ← polar_shiftT]
  rfl

lemma cart_rev [AxK.Theory] (r q) :
    cart r (flipX q) = Iso.rev.pos (cart r q) := by
  rw [Iso.pos_rev, cart, cart, ← polar_polarRev]
  rfl

lemma onto_shift (t z) : Function.Surjective (shift t z) := fun q =>
  ⟨shift (-t) (-z) q, by funext i; fin_cases i <;> simp [shift]⟩

lemma onto_flip : Function.Surjective flipQ := fun q =>
  ⟨flipQ q, by funext i; fin_cases i <;> simp [flipQ]⟩

lemma sign_flip (e : Bool) : (Wing.sign (!e) : K) = -Wing.sign e := by
  cases e <;> simp [Wing.sign]

end

namespace Evening

variable (h : Evening dw μ w i b)
include h

lemma run_az {u t z} (f : Sym.Az b v u t z) (a : q ∈ (plate i).slab 0) :
    run i b e u (shift t z q) = shift t z (run i b e v q) :=
  h.follows.az f _ a

lemma run_rev {u} (f : Sym.Rev b v u) (a : q ∈ (plate i).slab 0) :
    run i b (!e) u (flipQ q) = flipX (run i b e v q) :=
  h.follows.rev f _ a

lemma seat_az {u t z} (f : Sym.Az b v u t z) (a : q ∈ (plate i).slab 0) :
    seat i b e u (shift t z q) = seat i b e v q := by
  simp only [seat, scene, Scene.here, Scene.sample, h.run_az f a, gauge, gaugeK, measure]
  simp only [gateWith, shift, vec4_0, vec4_1, vec4_2, vec4_3, f.x, f.a]

lemma seat_rev {u} (f : Sym.Rev b v u) (a : q ∈ (plate i).slab 0) :
    seat i b (!e) u (flipQ q) = seat i b e v q := by
  simp only [seat, scene, Scene.here, Scene.sample, h.run_rev f a, gauge, gaugeK, measure]
  simp only [gateWith, towards, flipQ, flipX, vec4_2, vec4_3, sign_flip, neg_mul_neg, abs_neg,
    f.left, f.right, Grazing.blank]

lemma lease_az [AxK.Theory] {u t z} (f : Sym.Az b v u t z) :
    Lease i b u ((Iso.az t z).pos x) e (shift t z q) ↔ Lease i b v x e q := by
  rw [lease_iff, lease_iff]
  refine and_congr_right fun a => ?_
  rw [h.run_az (q := q) f a, cart_az, (pos_inj _).eq_iff]
  rfl

lemma lease_rev [AxK.Theory] {u} (f : Sym.Rev b v u) :
    Lease i b u (Iso.rev.pos x) (!e) (flipQ q) ↔ Lease i b v x e q := by
  rw [lease_iff, lease_iff]
  refine and_congr_right fun a => ?_
  rw [h.run_rev (q := q) f a, cart_rev, (pos_inj _).eq_iff,
      sign_flip, flipX, vec4_3, neg_mul_neg]

/-! ## Switching wings -/

lemma opposite (i₀ : i = 0) (l : Lease i b v x e q) :
    Lease i b v x (!e) (back q) ∧ seat i b (!e) v (back q) = seat i b e v q := by
  subst i
  have f : plate 0 = Plate.eq := board.plate_zero
  have n : K.real (plate 0).start = 0 := by rw [f, Plate.eq_start, map_zero]
  obtain ⟨a, -, c⟩ := lease_iff.mp l
  have y : run 0 b (!e) v (back q) = run 0 b e v q :=
    (h.glows.opposite f v).run (f ▸ a) e
  constructor
  · refine lease_iff.mpr ⟨⟨a.1,?_⟩, fun g => (g rfl).elim, y ▸ c⟩
    simpa only [n, zero_add, back, vec4_3, abs_neg] using a.2
  simp only [seat, scene, Scene.here, Scene.sample, y]
  simp only [gateWith, towards, n, zero_add, sign_flip, neg_mul, abs_neg, back, vec4_3, ite_true]
  rfl

lemma spool (a : Lease i b v x e q) : Spool b.hall x (run i b e v q) :=
  let g := h.locale.shape i e v
  let w := g.view a.slab
  let t := h.locale.tiny
  ⟨⟨t.s_pos, t.s_d.trans (t.d_small.trans (by norm_num))⟩, a.cart,
   (g.ready.radiusBox w.lat w.label).trans (by norm_num),
   w.abs.le.trans (by norm_num)⟩

lemma same_seat {r} (a : Lease i b v x e q) (a' : Lease i b v x e r) :
    seat i b e v r = seat i b e v q := by
  obtain ⟨k,n,rfl⟩ := (h.follows.same e v a.slab a'.slab).mp (a.cart.trans a'.cart.symm)
  exact h.seat_az (h.follows.deck v n) a.slab

variable [AxK.Theory]

lemma towards_side (a : Lease i b v x e q) (hi : i ≠ 0) :
    0 < Wing.sign e * latitude x := by
  rw [(h.spool a).lat]
  exact a.side hi

lemma same {e' r} (a : Lease i b v x e q) (a' : Lease i b v x e' r) :
    seat i b e' v r = seat i b e v q := by
  rcases show e' = e ∨ e' = !e by cases e <;> cases e' <;> simp with eq|eq
  · subst e'
    exact h.same_seat a a'
  subst e'
  by_cases hi : i = 0
  · let o := h.opposite hi a
    exact (h.same_seat o.1 a').trans o.2
  have l := h.towards_side a' hi
  rw [sign_flip, neg_mul, neg_pos] at l
  exact (l.not_gt (h.towards_side a hi)).elim

/-! ## Evaluation -/

lemma display (a : Lease i b v x e q) (t) :
    world i b v t x = (seat i b e v q).showAt i t := by
  let w : ∃ e q, (scene i b v).Lease i x e q := ⟨_,_,a⟩
  rw [world, Scene.world, dite_eq_left w, ← h.same a w.choose_spec.choose_spec]
  rfl

omit h [AxK.Theory] in
lemma otherwise (a : ¬∃ e q, Lease i b v x e q) (t) :
    world i b v t x = t.default :=
  dite_eq_right a

omit h [AxK.Theory] in
lemma gets {t} (n : world i b v t x ≠ t.default) : ∃ e q, Lease i b v x e q :=
  of_not_not fun w => n (otherwise w _)

lemma shade {t} (a : Lease i b v x e q) (n : world i b v t x ≠ t.default) :
    q ∈ (plate i).slab 0.0004 ∧ (i ≠ 0 → 0.1 ≤ Wing.sign e * run i b e v q 3) := by
  apply shade_ne_zero
  intro z
  apply n
  rw [h.display a, Sample.showAt, z, zero_mul, sub_zero, one_mul, zero_add]

lemma clear (a : Clear i b e v q) (t) :
    world i b v t (pin i b e v q).2 = (seat i b e v q).flag i t :=
  (h.display a.lease t).trans (a.showAt _)

lemma D (a : Clear i b e v q) (top) :
    world i b v (.depth top) (pin i b e v q).2 = edgeD i b top v q :=
  (h.clear a _).trans (seat_D ..)

lemma E (a : Clear i b e v q) (top) :
    world i b v (.retreat top) (pin i b e v q).2 = edgeE i b top v q :=
  (h.clear a _).trans (seat_E ..)

lemma positive (top v x) : 0 < world i b v (.retreat top) x := by
  by_cases l : ∃ e q, Lease i b v x e q
  · obtain ⟨e,q,a⟩ := l
    rw [h.display a]
    exact h.display_pos _
  rw [otherwise l]
  exact zero_lt_one

section
variable [GenericTheory]

lemma bounds (v j x) : world i b v (.val j) x ∈ Set.Icc (-70) 30 := by
  by_cases l : ∃ e q, Lease i b v x e q
  · obtain ⟨e,q,a⟩ := l
    rw [h.display a, h.display_val a.slab]
    exact score_bounds ..
  rw [otherwise l, FieldTag.default]
  exact ⟨le_rfl, by norm_num⟩

lemma support {j} (n : -70 < world i b v (.val j) x) :
    ∃ e q, Core i b e v q ∧ pin i b e v q = (v,x) ∧ board.viable i (q 2) ∧ 10 ≤ Bridge.gate i b e v q := by
  obtain ⟨e,q,a⟩ := gets n.ne'
  rw [h.display a, h.display_val a.slab] at n
  let k := h.core_value a.slab n
  exact ⟨_, _, k.1, a.pin, k.2⟩

lemma patch (n : 0 < world i b v .eye x) :
    ∃ e q, Core i b e v q ∧ pin i b e v q = (v,x) ∧ board.viable i (q 2) ∧
      |run i b e v q 3| ≤ 0.64 ∧ (i ≠ 0 → 0.478 ≤ Wing.sign e * run i b e v q 3) ∧
      |topD i b v q| ≤ 2 * p ^ 20 := by
  obtain ⟨e,q,a⟩ := gets n.ne'
  rw [h.display a, h.display_eye a.slab] at n
  let k := h.core_eye a.slab n
  exact ⟨_, _, k.1, a.pin, k.2, seat_eye_pos n⟩

lemma eye_bounds (v x) : world i b v .eye x ∈ Set.Icc 0 1 := by
  by_cases l : ∃ e q, Lease i b v x e q
  · obtain ⟨e,q,a⟩ := l
    rw [h.display a, h.display_eye a.slab]
    exact seat_eye_bounds
  rw [otherwise l, FieldTag.default]
  exact ⟨le_rfl, zero_le_one⟩

end

/-! ## Equivariant world fields -/

private lemma change {u y E P} (e₁ : Function.Surjective E) (e₂ : Function.Surjective P)
    (lease : ∀ {e q}, Lease i b u y (E e) (P q) ↔ Lease i b v x e q)
    (seat : ∀ {e q}, q ∈ (plate i).slab 0 → seat i b (E e) u (P q) = seat i b e v q)
    (t) :
    world i b u t y = world i b v t x := by
  by_cases a : ∃ e q, Lease i b v x e q
  · obtain ⟨e,q,a⟩ := a
    rw [h.display a, h.display (lease.mpr a), seat a.slab]
  rw [otherwise a]
  apply otherwise
  rintro ⟨e,q,j⟩
  obtain ⟨e,rfl⟩ := e₁ e
  obtain ⟨q,rfl⟩ := e₂ q
  exact a ⟨_,_,lease.mp j⟩

lemma az {u t z} (f : Sym.Az b v u t z) (tag x) :
    world i b u tag ((Iso.az t z).pos x) = world i b v tag x :=
  h.change Function.surjective_id (onto_shift t z) (h.lease_az f) (h.seat_az f) _

lemma tick {u t} (f : Wallet.Tick b v u t) (tag x) :
    world i b u tag (shiftT t x) = world i b v tag x := by
  rw [← Iso.pos_az_shift, h.az (tick_az f)]

lemma rot (f : Wallet.Still b) (v z tag x) :
    world i b v tag (rot z x) = world i b v tag x := by
  rw [← Iso.pos_az_rot, h.az (still_az f z)]

lemma rev (f : Wallet.Still b) (v tag x) :
    world i b v tag (rev x) = world i b v tag x := by
  rw [← Iso.pos_rev]
  exact h.change (fun e => ⟨!e,Bool.not_not _⟩) onto_flip
    (h.lease_rev (still_rev f)) (h.seat_rev (still_rev f)) _

/-! ## The depth and retreat fields are holomorphic near inner seats

Along an arc in a small disc about such a seat's pin:

* carve out an unwrapped Cartesian chart by the spool estimate,
* pull back to poses by the pin inverse; use that the run's drift
  with respect to the year parameter on the arc is also controlled,
  to be close in the *moving* chart,
* now apply `root_arc` to lift holomorphically, then read off the
  local formulas.
-/

open ZoomCalc.Cart

variable [GenericTheory]

omit [AxK.Theory] in
lemma drift (a : q ∈ (plate i).slab 0)
    {u} (hu : High (fare b) (u - v)) :
    High (fare b) (run i b e u q - run i b e v q) := by
  have n := ((hu.mono h.funds.2.1.le).abs_lt ExactPrice.one.low).le
  rw [abs_one] at n
  have z : |(0:K)| ≤ |u-v| := by rw [abs_zero]; exact abs_nonneg _
  have d := (h.glows.drift e).le (.inr ⟨le_refl |u-v|,z,z,n⟩) a
  have j (q) : shift 0 0 q = q := by funext k; fin_cases k <;> simp [shift]
  rw [j,j] at d
  have l := pow_le_one₀ h.locale.tiny.d_pos.le (h.locale.tiny.d_small.trans (by norm_num)) (n := s 640)
  apply high_size.mp
  apply hu.of_abs_le
  rw [abs_of_nonneg (size_nonneg _)]
  exact d.trans (mul_le_of_le_one_right (abs_nonneg _) l)

lemma unwrap {x r y} (a : Spool b.hall x r)
    (d : High (pinch b) (y - x)) :
    High (fare b) (Bridge.spool b.hall (r 1) y - r) := by
  obtain ⟨_,n,u,v⟩ := h.funds
  have s : High (fare b) (3 * size (y - x) / b.hall.s) :=
    (((Price.ofNat 3).mul_high (high_size.mpr d)).div h.season.coins.s.low).mono
      (by rw [zero_add]; exact le_sub_iff_add_le.mpr v)
  apply high_size.mp
  apply s.of_abs_le
  rw [abs_of_nonneg (size_nonneg _)]
  exact (a.lip ((Plate.tiny (d.mono (n.le.trans u))).trans (by norm_num))).trans (le_abs_self _)

omit h [AxK.Theory] [Block] in
lemma nearby_clear (a : Core i b e v q)
    {r u} (d : High 0 (r - q)) (l : High 0 (run i b e u r - run i b e v q)) :
    Clear i b e u r := by
  refine ⟨Plate.slab_adjust a.slab ?_ ?_, ?_⟩
  · exact (entry_sub ..).trans ((Plate.tiny d).trans (by norm_num))
  · exact (entry_sub ..).trans ((Plate.tiny d).trans (by norm_num))
  · intro hi
    have j := a.side hi
    have k := (entry_sub _ _ 3).trans (Plate.tiny l)
    cases e <;> simp [Wing.sign] at j ⊢ <;> klinear [j,k]

variable [ArcTheory] [ElemTheory] [IntegrationTheory]

lemma pose_arc (a : Core i b e v q)
    {p : K → Pin} (k : Arc p) (d : Set.MapsTo p delta (disc (pinch b) (pin i b e v q))) :
    ∃ r : K → Q K, Arc r ∧ ∀ t ∈ delta,
      ((p t).1, r t) ∈ disc (fare b) (v,q) ∧
      Clear i b e (p t).1 (r t) ∧ pin i b e (p t).1 (r t) = p t := by
  obtain ⟨_,n,c,_⟩ := h.funds
  let R := run i b e v q
  let x (t) := Bridge.spool b.hall (R 1) (p t).2
  let m (t) := run i b e (p t).1
  have s := h.spool a.clear.lease
  have near (t) (ht : t ∈ delta) : High (fare b) ((p t).1 - v) :=
    (d ht).fst.mono c
  have unwrap (t) (ht : t ∈ delta) : High (fare b) (x t - R) :=
    h.unwrap s (d ht).snd
  have l (t) (ht : t ∈ delta) : High (fare b) (x t - m t q) := by
    rw [← sub_sub_sub_cancel_right (x t) (m t q) R]
    exact (unwrap t ht).sub (h.drift a.outer (near t ht))
  have q₀ : q ∈ (plate i).slab 2e-6 := Plate.slab_mono (by norm_num) a.slab
  refine ⟨fun t => (plate i).root (m t) (x t), ?_, ?_⟩
  · have xa : Arc x := s.hol k.snd fun _ ht => (d ht).snd.mono (n.le.trans c)
    refine Plate.root_arc (q := fun _ => q) n.le (fun _ _ => h.locale.shape ..)
      (fun _ _ => q₀) l ?_ (Arc.const _) xa
    intro z za zn
    exact (h.glows.wide _).hol (v,q) (k.fst.pair za) fun t ht =>
      ((near t ht).pair (zn _ ht)).mono h.cost
  · intro t ht
    let g := h.locale.shape i e (p t).1
    let dr := g.root_disc q₀ n.le (l t ht)
    have eq := (g.root_spec (g.porch_disc q₀ n.le (l t ht))).2
    refine ⟨(near t ht).pair dr, nearby_clear a (dr.mono n.le) ?_, Prod.ext rfl ?_⟩
    · rw [eq]
      exact (unwrap t ht).mono n.le
    · change cart _ _ = _
      rw [eq]
      exact s.disc_inv ((d ht).snd.mono (n.le.trans c))

private lemma descend (a : Core i b e v q)
    {f : Pin → K} {g : K × Q K → K} (u : UniformZ (feeSpace dw) g)
    (s : ∀ {t r}, Clear i b e t r → f (pin i b e t r) = g (t,r)) :
    Hol f (disc (pinch b) (pin i b e v q)) := by
  intro p k d
  obtain ⟨r,R,l⟩ := h.pose_arc a k d
  refine (u.hol (v,q) (k.fst.pair R) (fun t ht => (l t ht).1.mono h.funds.1)).congr ?_
  intro t ht
  exact (s (l t ht).2.1).symm.trans (congrArg f (l t ht).2.2)

lemma holD (a : Core i b e v q) (top) :
    Hol (fun x => world i b x.1 (.depth top) x.2)
      (disc (pinch b) (pin i b e v q)) :=
  h.descend a (h.season.edgeD_uniform i top) (fun c => h.D c _)

lemma holE (a : Core i b e v q) (top) :
    Hol (fun x => world i b x.1 (.retreat top) x.2)
      (disc (pinch b) (pin i b e v q)) :=
  h.descend a (h.season.edgeE_uniform i top) (fun c => h.E c _)

end Evening

end

/-!
# Rendering the world fields

The fields descend from images of one or two pose slabs, modulo deck
translations and wing swaps. To read a world point:

* unwrap through some longitude selector;
* test each wing for a satisfactory lift prompt;
* if the test passes, solve back to a pose (even at equality there is
  room) and take the reading;
* if neither test passes the reading will be the default regardless.

In particular it doesn't matter in the zoom whether the real tests
agree on trying a wing, or which longitude they try. The selected
lift renders some unwrapped longitude if off-axis; then the descent
theorems guarantee exact agreement despite these choices.

We also prepare the reading of the normal field using a financed
derivative renderer.
-/

section

section

/-! ## Longitude

A selector of polar representatives that renders *some* valid
longitude lift through dequantizing, whenever off-axis.
-/

open scoped Real

private def center (p : V 4) : ℝ :=
  if p 1 ^ 2 ≥ p 2 ^ 2 then (if 0 ≤ p 1 then 0 else π)
  else (if 0 ≤ p 2 then π/2 else -(π/2))

@[no_expose] def fore (p : V 4) : V 4 :=
  Ax.polarInv (center p) p

private lemma center_bound (p : V 4) : |center p| ≤ π := by
  rw [center]
  split <;> split <;> rw [abs_le] <;> constructor <;> linarith only [Real.pi_pos]

private lemma selected (p : V 4) :
    Ax.cylrad p ≤ 2 * Ax.rot (-center p) p 1 := by
  apply le_of_sq_le_sq _ _
  · rw [Ax.cylrad_sq, center]
    split <;> split <;> simp [Ax.rot] <;>
      linarith [sq_nonneg (p 1), sq_nonneg (p 2)]
  · rw [center]
    split <;> split <;> simp [Ax.rot] <;> linarith

variable [Zoom]

lemma fore_reads [AxK.Theory] {p : KV 4} {u : Hy (V 4)} (h : Reads p u)
    (hp : 0 < AxK.cylrad p) :
    ∃ q ∈ AxK.polarDom, AxK.polar q = p ∧ Reads q (fore u) := by
  have hm : Moderate (center u) := by
    refine (Moderate.const π).of_bound ?_
    exact .of_abs_le (.of_forall <| (center_bound u).trans (le_abs_self _))
  obtain ⟨z,hz⟩ := hm.exists_value
  have r := (AxK.model_rot trivial (hz.neg.pair h)).apply 1
  have l := (AxK.model_cylrad trivial h).le ((Reads.ofNat 2).mul r)
      (.of_forall (selected u))
  have t : p ∈ AxK.polarTarget z :=
    pos_of_mul_pos_right (hp.trans_le l) (by norm_num)
  refine ⟨_,(AxK.polarInv_maps t).1,AxK.polar_polarInv t,?_⟩
  exact AxK.model_polarInv t (hz.pair h)

/-! ## Guarded rendering of normals

Scale used to finance recovering a derivative; we only need this
where a patch cutoff (`e`, for eye) is active. We can also divide
here without tracking transversality except in specific applications:
use a clamped ratio.
-/

def ratio {A} [Field A] [LinearOrder A] (e a b : A) : A :=
  (max 0 (min 1 (8*e - 1))) * (a * b / max 1 (b * b))

private lemma ratio_reads {e a b : K} {e' a' b' : Hy ℝ}
    (he : Reads e e') (h : 1 ≤ 8 * e → Reads a a' ∧ Reads b b') :
    Reads (ratio e a b) (ratio e' a' b') := by
  rcases lt_or_ge (8 * e) 1 with h₀|h₁
  · simp only [ratio]
    rw [max_eq_left (min_le_of_right_le (sub_nonpos.mpr h₀.le)), zero_mul]
    refine Reads.zero.congr ?_
    filter_upwards [((Reads.ofNat 8).mul he).ev_lt Reads.one h₀] with _ h'
    rw [max_eq_left (min_le_of_right_le (sub_nonpos.mpr h'.le)), zero_mul]
  · obtain ⟨ha,hb⟩ := h h₁
    exact (Reads.zero.max (Reads.one.min (((Reads.ofNat 8).mul he).sub Reads.one))).mul
      ((ha.mul hb).div (Reads.one.max (hb.mul hb))
        (zero_lt_one.trans_le (le_max_left ..)).ne')

lemma ratio_eq {e b : K} (he : 0.3 ≤ e) (hb : 1 ≤ |b|) (a) :
    ratio e a b = a / b := by
  have n : b ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hb)
  have t : 1 ≤ 8 * e - 1 := by linarith
  have l : 1 ≤ b * b := by
    rw [← abs_mul_abs_self]
    exact one_le_mul_of_one_le_of_one_le hb hb
  rw [ratio, min_eq_left t, max_eq_right zero_le_one, one_mul, max_eq_right l,
    mul_div_mul_right _ _ n]

/-- The displayed radial-normalized normal where eye `e` is at least 0.3
and the spatial radial derivative of depth has magnitude at least 1. -/
def normal (d : KV 4 → K) (p : KV 4) (e : K) : KV 4 := fun i =>
  ratio e (difZ d p (Pi.single i 1)) (difZ d p (AxK.dr p))

def normalRaw (s : ℝ) (d : V 4 → ℝ) (p : V 4) (e : ℝ) : V 4 := fun i =>
  ratio e (Render.difZ s d p (Pi.single i 1)) (Render.difZ s d p (Ax.dr p))

lemma normal_time [AxK.Theory] {d d' : KV 4 → K} {t : K}
    (eq : ∀ p, d' (AxK.shiftT t p) = d p) (p : KV 4) (e : K) :
    normal d' (AxK.shiftT t p) e = normal d p e := by
  have l (v) : difZ d' (AxK.shiftT t p) v = difZ d p v := by
    apply difZ_congr_line
    exact Filter.Eventually.of_forall fun _ => by
      rw [← eq, AxK.shiftT_eq_add_smul, AxK.shiftT_eq_add_smul, add_right_comm]
  funext i
  simp only [normal, AxK.dr_shiftT, l]

variable [AxK.Theory] [TransferTheory] [FilterTheory]

lemma normal_reads {s : Hy ℝ} {σ e : K} {w : ℝ} {d : KV 4 → K} {d' : Hy (V 4 → ℝ)}
    {p : KV 4} {p' : Hy (V 4)} {e' : Hy ℝ}
    (sR : Reads σ s) (sp : ExactPrice w σ) (wp : 0 < w)
    (ok : 0.125 ≤ e →
      0 < AxK.srad p ∧ ModelsOn d d' (disc w p) ∧ Hol d (disc w p))
    (hp : Reads p p') (he : Reads e e') :
    Reads (normal d p e) (normalRaw s d' p' e') := by
  intro i
  apply ratio_reads he
  intro h
  obtain ⟨h₀,h₁,h₂⟩ := ok (by linarith)
  constructor
  · apply h₁.render_difZ h₂ sR sp wp le_rfl hp
    intro j
    by_cases e : j = i
    · simpa [e] using Reads.one
    · simpa [e] using Reads.zero
  · exact h₁.render_difZ h₂ sR sp wp le_rfl hp (AxK.model_dr h₀ hp)

end

/-! ## Guarded prompts -/

section

variable {A : Type} [Field A]

/-- Polar to chart-position coordinates. -/
def tuck (s : A) (y : Q A) :=
  vec4 (y 0) (y 1) ((y 2 - 3) / s) (y 3)

/-- Confidence in an unwrapped prompt. -/
def margin [LinearOrder A] (i : Track) (start : A) (e : Bool) (y : A) (q : Q A) :=
  min (min (10000 * q 2 - 602) (2518 - 10000 * q 2))
    (min (12488 - 10000 * |start + q 3|) (min (968 - 1000 * |y|)
      (if i = 0 then 1 else 20 * (Wing.sign e * y) - 1)))

end

section
variable [Zoom]

/-- Conditional execution: at the threshold, each case must read
the same value. -/
lemma branch {a b k : K} {a' b' l r : Hy ℝ}
    (ha : Reads a a') (hb : Reads b b')
    (hl : a ≤ b → Reads k l) (hr : b ≤ a → Reads k r) :
    Reads k (if a' ≤ b' then l else r) := by
  by_cases h : Ev (a' ≤ b')
  · apply (hl (ha.le hb h)).congr
    filter_upwards [h] with _ h using (ite_eq_left h).symm
  · have n := ev_not.mpr h
    have g : Ev (b' ≤ a') := by
      filter_upwards [n] with _ h using (lt_of_not_ge h).le
    apply (hr (hb.le ha g)).congr
    filter_upwards [n] with _ h using (ite_eq_right h).symm

lemma tuck_reads {s : K} {s' : Hy ℝ} {y : Q K} {y' : Hy (Q ℝ)}
    (hs : Reads s s') (n : s ≠ 0) (hy : Reads y y') :
    Reads (tuck s y) (tuck s' y') := by
  intro i; fin_cases i
  · exact hy.apply 0
  · exact hy.apply 1
  · exact ((hy.apply 2).sub (.ofNat 3)).div hs n
  · exact hy.apply 3

lemma physical_tuck {s : K} (n : s ≠ 0) (y) :
    physical s (tuck s y) = y := by
  funext i; fin_cases i <;> try rfl
  simp [physical, tuck, mul_div_cancel₀ _ n]

lemma margin_reads {a y : K} {a' y' : Hy ℝ} {q : Q K} {q' : Hy (Q ℝ)}
    (ha : Reads a a') (hy : Reads y y') (hq : Reads q q') (i e) :
    Reads (margin i a e y q) (margin i a' e y' q') := by
  have r := (Reads.ofNat 10000).mul (hq.apply 2)
  refine ((r.sub (.ofNat _)).min ((Reads.ofNat _).sub r)).min
    (((Reads.ofNat _).sub ((Reads.ofNat _).mul (ha.add (hq.apply 3)).abs)).min
      (((Reads.ofNat _).sub ((Reads.ofNat _).mul hy.abs)).min ?_))
  split
  · exact Reads.one
  · exact ((Reads.ofNat _).mul ((sign_reads e).mul hy)).sub .one

end

variable [Request] [Design] [Forecast] [Block] [Grain]

def test [Zoom] (i : Track) (e : Bool) (y : Q K) :=
  margin i (K.real (plate i).start) e (y 3) ((plate i).prompt (Wing.sign e) y)

def testRaw (i : Track) (e : Bool) (y : Q ℝ) :=
  margin i (plate i).start e (y 3) ((plate i).promptRaw (Wing.sign e) y)

namespace Scene

variable (c : Scene ℝ) (i : Track) (t : FieldTag)

def litRaw (e : Bool) (y : Q ℝ) :=
  (c.hereRaw i e ((plate i).rootRaw (Wing.sign e) (c.run e) y)).showAt i t

/-- Attempt lifts of a polar representative to either slab. -/
def tryRaw (y : Q ℝ) :=
  if 0 ≤ testRaw i true y then c.litRaw i t true y
  else if 0 ≤ testRaw i false y then c.litRaw i t false y
  else t.default

def worldRaw (x : Q ℝ) :=
  if 0.1 ≤ Ax.cylrad x then c.tryRaw i t (tuck c.hall.s (fore x)) else t.default

end Scene

variable [Zoom]

open AxK

variable {i : Track} {b : Brochure} {e : Bool} {v : K} {q x y : Q K}

section
omit [Request] [Design] [Forecast] [Block]

lemma test_nonneg (a : 0 ≤ test i e y) :
    (plate i).porch (Wing.sign e) y ∧ (i ≠ 0 → 0 < Wing.sign e * y 3) := by
  unfold test margin at a
  refine ⟨?_, ?_⟩
  · klinear (expand := [Plate.porch, Plate.slab]) [a]
  · intro hi; rw [ite_eq_right hi] at a
    klinear [a]

lemma test_pos (hl : |y 3| ≤ 0.967)
    (hs : (plate i).prompt (Wing.sign e) y ∈ (plate i).slab 0.0003)
    (ha : i ≠ 0 → 0.1 ≤ Wing.sign e * y 3) : 0 < test i e y := by
  unfold test margin
  split
  · klinear (expand := [Plate.slab]) [hl, hs]
  · rename_i hi
    klinear (expand := [Plate.slab]) [hl, hs, ha hi]

lemma test_eq {r : Q K} (h₂ : y 2 = r 2) (h₃ : y 3 = r 3) :
    test i e y = test i e r := by
  simp only [test, margin, Plate.prompt, vec4_2, vec4_3, h₂, h₃]

lemma test_reads (p : (plate i).Ready) {y' : Hy (Q ℝ)} (hy : Reads y y') (e) :
    Reads (test i e y) (testRaw i e y') :=
  margin_reads (Reads.real _) (hy.apply _) (p.prompt_reads (sign_reads e) hy) _ _

end

/-! ## Rendering -/

variable [Tube] [AxK.Theory]

/-- Polar representative in chart-position coordinates. -/
structure Unwrap (b : Brochure) (x y : Q K) : Prop where
  world : cart b.hall.s y = x
  lat : y 3 = latitude x
  rad : y 2 = b.hall.R x

namespace Evening

variable {dw w : ℝ} {μ : K} (h : Evening dw μ w i b)
include h

lemma pose_unwrap {x' : Hy (Q ℝ)} (hx : Reads x x') (n : 0.1 ≤ cylrad x) :
    ∃ y, Unwrap b x y ∧ Reads y (tuck b.print.hall.s (fore x')) := by
  obtain ⟨z,m,rfl,r⟩ := fore_reads hx (lt_of_lt_of_le (by norm_num) n)
  have s := h.locale.tiny.s_pos.ne'
  refine ⟨_, ⟨?_, ?_, ?_⟩, tuck_reads h.link.s s r⟩
  · rw [cart, physical_tuck s]
  · exact (latitude_polar m).symm
  · rw [R_eq, srad_polar m]; rfl

lemma off (a : cylrad x ≤ 0.1) (v t) : world i b v t x = t.default := by
  by_contra n
  obtain ⟨_,_,l⟩ := gets n
  exact absurd ((h.spool l).cyl.trans a) (by norm_num)

lemma pass {t} (p : Unwrap b x y) (n : world i b v t x ≠ t.default) :
    ∃ e, 0 < test i e y := by
  obtain ⟨e,q,a⟩ := gets n
  refine ⟨e,?_⟩
  have s := h.spool a
  have g := h.locale.shape i e v
  obtain ⟨u,w⟩ := h.shade a n
  rw [test_eq (p.rad.trans s.R_eq) (p.lat.trans s.lat)]
  apply test_pos (g.pos a.slab).latitude _ w
  exact Plate.slab_mono (by klinear [g.tiny.2]) (g.prompt_slab (by norm_num) u)

variable [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
variable {l : Hy (Ledger ℝ)} (r : (b.ledger v).Link l) {y' : Hy (Q ℝ)}
include r

lemma lit (p : Unwrap b x y) (ry : Reads y y') (a : 0 ≤ test i e y) (t) :
    Reads (world i b v t x) ((sceneRaw b.print l i).litRaw i t e y') := by
  obtain ⟨m,s⟩ := test_nonneg a
  have g := h.locale.shape i e v
  obtain ⟨u,rfl'⟩ := g.root_spec m
  have seat : Lease i b v x e ((plate i).root (run i b e v) y) :=
    lease_iff.mpr ⟨u, by rw [rfl']; exact ⟨s,p.world⟩⟩
  have rq := g.root_reads m (sign_reads e) ry ((h.runs r).mono (Set.subset_univ _))
  rw [h.display seat]
  exact (h.sample r rq).showAt i t

lemma attempt (p : Unwrap b x y) (ry : Reads y y') (t) :
    Reads (world i b v t x) ((sceneRaw b.print l i).tryRaw i t y') := by
  have g := test_reads (h.locale.shape i true v).ready ry
  refine branch Reads.zero (g true) (fun a => h.lit r p ry a t) fun a => ?_
  refine branch Reads.zero (g false) (fun j => h.lit r p ry j t) fun j => ?_
  have w : world i b v t x = t.default := by
    by_contra n
    obtain ⟨_|_,lt⟩ := h.pass p n
    · exact lt.not_ge j
    · exact lt.not_ge a
  rw [w]
  exact t.default_reads

lemma fields (t) :
    Models (world i b v t) ((sceneRaw b.print l i).worldRaw i t) := by
  intro x _ x' hx
  refine branch (show Reads (0.1:K) _ from sci_reads ..) (model_cylrad trivial hx) ?_ ?_
  · intro a
    obtain ⟨_,p,ry⟩ := h.pose_unwrap hx a
    exact h.attempt r p ry t
  · intro n
    rw [h.off n]
    exact t.default_reads

end Evening

end

/-!
# Delivering the bridge sleeves
-/

variable [Request] [Design] [Forecast]

/-! ## Forming the sleeves -/

section

variable {A : Type} [Zero A]

def withNormal (i : Track) (fields : FieldTag → Q A → A)
    (N : (Q A → A) → Q A → A → Q A) : Sleeve A where
  val w := fields (.val w)
  apron := fields (.val false)
  panel P := {
    depth := fields (.depth true)
    retreat := fields (.retreat true)
    eye x := if P = window i then fields .eye x else 0
    normal x := N (fields (.depth true)) x (fields .eye x) }

end

variable [Block] [Grain] [Tube]

def cloth [Zoom] (p : Hy Print) (l : Ledger K) (i : Track) :=
  withNormal i ((sceneK p l i).world i) normal

def clothRaw (p : Print) (l : Ledger ℝ) (i : Track) :=
  withNormal i ((sceneRaw p l i).worldRaw i) (normalRaw (step p))

@[instance_reducible]
def makeCharts : Charts where
  D i b t x := world i b x.1 (.depth t) x.2
  E i b t x := world i b x.1 (.retreat t) x.2

attribute [local instance] makeCharts

variable [AxK.Theory] [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
variable [TransferTheory] [FilterTheory]

section
variable [Zoom]

def sleeve (i : Track) (b : Brochure) (v : K) :=
  withNormal i (world i b v) normal

namespace Evening

variable {dw w : ℝ} {μ : K} {i : Track} {b : Brochure}
variable (h : Evening dw μ w i b)
include h

omit [TransferTheory] [FilterTheory] in
lemma slice {v x} (e : 0 < world i b v .eye x) :
    0 < AxK.srad x ∧ Hol (world i b v (.depth true)) (disc (pinch b) x) := by
  obtain ⟨_,_,a,k,_⟩ := h.patch e
  have z := (h.spool a.clear.lease).srad_bounds.1
  rw [k] at z
  refine ⟨lt_of_lt_of_le (by norm_num) z, ?_⟩
  have d := h.holD a true
  rw [k] at d
  intro p r t
  have m : Set.MapsTo (fun z => (v,p z)) delta (disc (pinch b) (v,x)) :=
    fun _ j => (show High _ (v-v) by rw [sub_self]; exact High.zero).pair (t j)
  have c := d ((Arc.const v).pair r) m
  exact c

lemma cloth_link {v} {l : Hy (Ledger ℝ)} (r : (b.ledger v).Link l) :
    (sleeve i b v).Link (clothRaw b.print l i) where
  val _ := h.fields r _
  apron := h.fields r _
  panel P := {
    depth := h.fields r _
    retreat := h.fields r _
    eye := by
      intro x _ x' a
      simp only [sleeve, clothRaw, withNormal]
      split
      · exact h.fields r _ trivial a
      · exact Reads.zero
    normal := by
      intro x _ x' a
      obtain ⟨_,m,j⟩ := h.read_step
      apply normal_reads m j (h.funds.2.1.trans_le h.funds.2.2.1) _ a (h.fields r _ trivial a)
      intro e
      obtain ⟨s,t⟩ := h.slice (lt_of_lt_of_le (by norm_num) e)
      exact ⟨s,(h.fields r _).mono (Set.subset_univ _),t⟩ }

variable (l : Literate b)
include l

omit [TransferTheory] [FilterTheory] in
lemma lifts (tag) : Lifts (fun x : Pin => world i b x.1 tag x.2) :=
  l.lifts (fun z => (sceneRaw b.print z i).worldRaw i tag) (fun _ _ r => h.fields r tag)

lemma visible (P) : Wallet.Visible b (fun t => (sleeve i b t).panel P) where
  eye v x := by
    simp only [sleeve, withNormal]
    split
    · exact h.eye_bounds _ _
    · exact ⟨le_rfl, zero_le_one⟩
  retreat := h.positive _
  lifts_eye := l.lifts (fun z => ((clothRaw b.print z i).panel P).eye)
    (fun _ _ r => ((h.cloth_link r).panel P).eye)
  lifts_normal := l.lifts (fun z => ((clothRaw b.print z i).panel P).normal)
    (fun _ _ r => ((h.cloth_link r).panel P).normal)
  lifts_depth := h.lifts l _
  lifts_retreat := h.lifts l _
  echo_eye k x := by simp only [sleeve, withNormal, h.tick k]
  echo_depth k := h.tick k _
  echo_retreat k := h.tick k _
  echo_normal k x := by
    simp only [sleeve, withNormal, h.tick k]
    exact normal_time (h.tick k _) _ _

lemma kept : Kept i b (sleeve i b) (fun p l => clothRaw p l i) where
  apron _ := rfl
  bounds := h.bounds
  visible := h.visible l
  lifts _ := h.lifts l _
  link r := h.cloth_link r
  echo k _ := h.tick k _
  rot k _ _ _ := h.rot k _ _ _
  rev k _ _ := h.rev k _ _
  liftsD _ := h.lifts l _
  liftsE _ := h.lifts l _
  pos _ _ := h.positive _ _ _
  depth _ _ _ := rfl
  retreat _ _ _ := rfl
  blank k _ _ := ite_eq_right k
  normal t x P := by
    simp only [sleeve, withNormal]
    split
    · intro e
      rw [Heel.ray_dr]
      exact fun k j => ratio_eq e k _
    · norm_num
  D c := h.D c.clear
  E c := h.E c.clear
  holD c top := ⟨_, h.holD c top⟩
  holE c top := ⟨_, h.holE c top⟩
  value c w := h.clear c.clear (.val w)
  eye c a j := by
    simp only [sleeve, withNormal, ite_true, h.clear c.clear]
    exact seat_light a j
  support k := h.support k
  patch := by
    simp only [sleeve, withNormal]
    intro v P x
    split
    · exact fun k => ⟨by assumption, h.patch k⟩
    · simp

end Evening

end

@[instance_reducible]
def makeSleeves : Sleeves where
  raw := clothRaw
  k := cloth

attribute [local instance] makeSleeves

theorem makeSafe [PiecerAll] [Aperture] [Vista] [Bell] [Rider] [Wired] : Safe where
  safe := by
    intro _ _ _ _ roof a i hp ha g f l y m
    have silk : Wallet.silk (role i) a.b i.val = sleeve i a.b := by
      funext v
      rw [Wallet.silk, Wired.k]
      change cloth .. = _
      rw [cloth, sceneK_eq ha]
      rfl
    simp only [Guarded, silk, Wired.raw]
    exact (evening ha g f l y m).kept ha.literate

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Bridge.Keeper.makeCharts
  SmoothBranching.ADS.Ext.Relay.Bridge.Keeper.makeSleeves
  SmoothBranching.ADS.Ext.Relay.Bridge.Keeper.makeSafe

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Keeper
