module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spine.RGeometryGlideCounterPilot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Encore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Sleeve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Shaft
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Finance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastReprise

/-!
# Replaying glider arcs

Observe rays as in `Glide.Cinema`, using stationary viewing
coordinates even in the moving geometries of the relay.
Here we prove exact matching properties:

* Symmetry (axial rotation plus time translation; reversal). The
  launch around one view becomes the launch around the other, by a
  simple shift of labels. We see this by considering the entire
  stationary arc and differentiating.
* Prefix agreement. If the two metrics agree around the observed
  path we get the very same observations.

In both arguments we first compare at the level of the **unit**
guides (before adding the fine optical strips).

We then combine these results with the bare optical strips.
This gives symmetry of launch phases/data and also precise
compatibility between crops, before we even put in the paints.
In `Rerun` we'll extend the properties through the paints and
use them for the A-layer reprises and surveys.

See ADS rgeo ("Short reflected arcs and the cap", "Local nominal
metrics"). Here simple strip grids work even for
the long arcs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Gang

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith
open Ultra ZoomCalc DSL Geod Stage Rotate T.Glide
open scoped Matrix

section Replay
variable [Zoom]

section Environs

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap]
  [FlightTheory] [Cinema]

/-- Our theater and flight deck, with a little room at the
hinges. -/
structure StageReady (h : Hall K) (dw : ℝ) : Prop where
  flight : Station h dw FlightTheory.threshold
  film : Station h dw Cinema.threshold
  nonneg : 0 ≤ dw
  d_pos : 0 < h.d
  small : h.d ≤ 1 / 2
  tip_le : tip h ≤ gap h
  length : 1000 * gap h ≤ h.ann.a * h.ann.quiet

namespace StageReady

variable {h : Hall K} {dw : ℝ} (r : StageReady h dw)
include r

theorem studio : Studio h dw Cinema.camera :=
  Cinema.plays r.film

theorem op (m : Model) : Operates h dw m (Table.of h m) :=
  FlightTheory.operates r.flight m

theorem gap_pos : 0 < gap h := pow_pos r.d_pos _
theorem tip_pos : 0 < tip h := pow_pos r.d_pos _

theorem reg : h.ann.Regular (dw * s 602) := by
  obtain ⟨_, _, _, _, _, _, hw, h⟩ := r.flight.data
  exact h.regular.mono hw

theorem pos : 0 < h.ann.a := r.reg.a.pos

theorem span {v : View} (hv : v.Good h) : v.Span h :=
  ⟨hv.1, lt_of_lt_of_le (mul_pos (by norm_num) r.gap_pos) hv.2⟩

theorem near {p} (hp : |h.ann.x p| ≤ 5 * tip h) : h.ann.Near p := by
  have h₁ : |p - h.ann.pdag| ≤ h.ann.quiet := by
    apply le_of_mul_le_mul_left _ r.pos
    rw [← abs_of_pos r.pos, ← abs_mul, abs_of_pos r.pos]
    exact hp.trans (by karith [r.tip_le, r.length, r.gap_pos])
  calc
    |p - h.ann.p₀| ≤ |p - h.ann.pdag| + |h.ann.pdag - h.ann.p₀| := abs_sub_le ..
    _ < h.ann.near := by karith [h₁, r.reg.pdag, r.reg.quiet_small, r.reg.quiet.pos]

theorem wide {p} (hp : |h.ann.x p| ≤ 5 * tip h) : h.ann.Wide p :=
  r.reg.near_wide (r.near hp)

theorem arc_width (k : Leg) :
    k.hinge - k.lo h.ann ∈ Set.Icc h.ann.quiet 2 ∧
    k.hi h.ann - k.hinge ∈ Set.Icc h.ann.quiet 2 := by
  have pair {o : K} (ho : 10 * h.ann.door < o ∧ o < 1 / 100) :
      o ∈ Set.Icc h.ann.quiet 2 ∧ K.pi / 2 - o ∈ Set.Icc h.ann.quiet 2 := by
    have q : h.ann.quiet ≤ o := by
      karith [ho.1, r.reg.quiet_lt_door, r.reg.quiet.pos]
    have pl : 2 ≤ K.pi := by
      simpa only [K.pi, map_ofNat] using K.real_strictMono.monotone Real.two_le_pi
    have pr : K.pi ≤ 4 := by
      simpa only [K.pi, map_ofNat] using K.real_strictMono.monotone Real.pi_le_four
    exact ⟨⟨q, by karith [ho.2]⟩, by
      constructor <;> karith [pl, pr, q, ho.2, r.reg.quiet.pos]⟩
  obtain ⟨rl, rs⟩ := pair r.reg.offR
  obtain ⟨ll, ls⟩ := pair r.reg.offL
  cases k <;> simp only [Leg.lo, Leg.hi, Leg.hinge]
  · simpa using rl
  · refine ⟨rs, ?_⟩
    convert ls using 1; karith
  · simpa using ll
  · constructor
    · convert ls using 1; karith
    · convert rs using 1; karith

theorem on_path {v u : View} (hv : v.Good h) (hk : u.leg = v.leg) (hx : u.x = v.x)
    (hy : u.Y ∈ v.path h) : u.Good h := by
  let k := v.leg
  suffices u.Y ∈ Set.Icc (h.ann.a * k.lo h.ann + 0.8 * gap h)
      (h.ann.a * k.hi h.ann - 0.8 * gap h) by
    refine ⟨hx.symm ▸ hv.1, ?_⟩
    rw [View.margin, hk]
    exact le_min (le_sub_iff_add_le'.mpr this.1) (le_sub_comm.mp this.2)
  apply Set.uIcc_subset_Icc _ _ hy
  · obtain ⟨lo, hi⟩ := r.arc_width k
    dsimp [k] at *
    constructor
    · karith [r.pos * lo.1, r.length, r.gap_pos]
    · karith [r.pos * hi.1, r.length, r.gap_pos]
  · obtain ⟨hl, hr⟩ := le_min_iff.mp hv.2
    exact ⟨le_sub_iff_add_le'.mp hl, le_sub_comm.mp hr⟩

end StageReady

/-- The stationary view corresponding to a coordinate pair.
Here time is for the unit guide. -/
def view (h : Hall K) (m : Model) (e : Bool) (z : Coord K) : View :=
  (Table.of h m).view h m e z

end Environs

theorem uIcc_mul {a b x : K} (hx : x ∈ Set.uIcc a b) (k : K) :
    k * x ∈ Set.uIcc (k * a) (k * b) := by
  rcases le_total 0 k with h | h
  · exact (monotone_id.const_mul h).mapsTo_uIcc hx
  · have d : Antitone (k * ·) := fun _ _ g => mul_le_mul_of_nonpos_left g h
    exact d.mapsTo_uIcc hx

section
variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap]
  [FlightTheory] [Cinema]

variable {h : Hall K} {m : Model} {e : Bool} {z : Coord K}
omit [Cinema] in
theorem view_path {s : K} (hs : s ∈ Set.uIcc 0 z.2) :
    (view h m e (z.1, s)).Y ∈ (view h m e z).path h := by
  let k := m.leg e
  let c : K := Wing.sign e
  have hc : c * s ∈ Set.uIcc (c * 0) (c * z.2) := uIcc_mul hs c
  rw [mul_zero] at hc
  change _ ∈ Set.uIcc (h.ann.a * k.hinge) _
  have d : Monotone (k.hinge + ·) := fun _ _ h => add_le_add le_rfl h
  have d' := uIcc_mul (d.mapsTo_uIcc hc) h.ann.a
  rw [add_zero] at d'
  exact d'

omit [Cinema] in
theorem view_leg : (view h m e z).leg = m.leg e := rfl

omit [Cinema] in
theorem view_x : (view h m e z).x = level h.ann z.1 := rfl

omit [Cinema] in
theorem view_x_time (z : Coord K) (s : K) :
    (view h m e (z.1, s)).x = (view h m e z).x :=
  (view_x (z := (z.1, s))).trans (view_x (z := z)).symm

namespace StageReady
variable {dw : ℝ} (r : StageReady h dw)
include r

theorem base (hz : (view h m e z).Good h) : Base h z.1 :=
  hz.1.trans (by karith [r.tip_pos])

theorem time (hz : (view h m e z).Good h) : |z.2| ≤ 2 := by
  let k := m.leg e
  have g := (r.span hz).2.le
  obtain ⟨lo, hi⟩ := le_min_iff.mp g
  have lo : k.lo h.ann ≤ k.hinge + Wing.sign e * z.2 :=
    le_of_mul_le_mul_left (sub_nonneg.mp lo) r.pos
  have hi : k.hinge + Wing.sign e * z.2 ≤ k.hi h.ann :=
    le_of_mul_le_mul_left (sub_nonneg.mp hi) r.pos
  obtain ⟨wl, wr⟩ := r.arc_width k
  have h₁ : |Wing.sign e * z.2| ≤ 2 :=
    abs_le.mpr ⟨by karith [lo, wl.2], by karith [hi, wr.2]⟩
  rw [abs_mul, show |(Wing.sign e : K)| = 1 by cases e <;> simp [Wing.sign], one_mul] at h₁
  exact h₁

theorem prefix_view (hz : (view h m e z).Good h) {s} (hs : s ∈ Set.uIcc 0 z.2) :
    (view h m e (z.1, s)).Good h :=
  r.on_path hz ((view_leg (z := (z.1, s))).trans (view_leg (z := z)).symm)
    (view_x_time z s) (view_path hs)

end StageReady
end

/-! ## Stationary symmetry -/

/-- Symmetry to be played on one wing. -/
inductive Cue
  | spin (t z : K)
  | reversal

namespace Cue
variable (c : Cue)

def iso : Cue → Iso
  | .spin t z => .az t z
  | .reversal => .rev

def flip : Cue → Bool
  | .spin .. => false
  | .reversal => true

def wing (e : Bool) : Bool := xor e c.flip

def shift : Cue → Bool → Launch K
  | .spin t z => offset t z
  | .reversal => fun _ => 0

theorem leg (m : Model) (e : Bool) :
    m.leg (c.wing e) = if c.flip then (m.leg e).rev else m.leg e := by
  cases c <;> simp [wing, flip, Leg.rev_leg]

theorem height (e : Bool) : c.shift e 2 = 0 := by
  cases c
  · simp [shift, offset]
  · rfl

theorem depth (e : Bool) (b : Ann K) (l : Launch K) :
    level b (l + c.shift e) = level b l := by
  simp only [level, Pi.add_apply, height, add_zero]

private def wrap (k : Leg) : K := match k with
  | .right => 0
  | _ => 2 * K.pi

private theorem wrap_sum (k : Leg) :
    k.rev.hinge + k.hinge = wrap k := by
  cases k <;> simp only [Leg.rev, Leg.hinge, wrap] <;> karith

private theorem mirror (k : Leg) (b : Ann K) :
    k.rev.lo b + k.hi b = wrap k ∧
    k.rev.hi b + k.lo b = wrap k := by
  cases k <;> simp only [Leg.rev, Leg.lo, Leg.hi, wrap] <;> constructor <;> karith

private def margin (k : Leg) (b : Ann K) (s : K) : K :=
  min (b.a * (k.hinge + s) - b.a * k.lo b)
    (b.a * k.hi b - b.a * (k.hinge + s))

private theorem rev_margin (k : Leg) (b : Ann K) (s : K) :
    margin k.rev b (-s) = margin k b s := by
  unfold margin
  obtain ⟨lo, hi⟩ := mirror k b
  rw [min_comm]
  congr 1
  · karith [hi * b.a, wrap_sum k * b.a]
  · karith [lo * b.a, wrap_sum k * b.a]

private theorem opp (e : Bool) :
    (Wing.sign (!e) : K) = -Wing.sign e := by cases e <;> simp [Wing.sign]

private theorem arc (m : Model) (e : Bool) (b : Ann K) (s : K) :
    margin (m.leg (c.wing e)) b (Wing.sign (c.wing e) * s) =
      margin (m.leg e) b (Wing.sign e * s) := by
  cases c
  · simp [wing, flip]
  · simpa [wing, flip, opp, neg_mul, Leg.rev_leg] using rev_margin (m.leg e) b (Wing.sign e * s)

section
variable (p : Table K) (b : Ann K) (m : Model) (e : Bool) (l : Launch K)

private def start :=
  p.origin b e (m.leg e).hinge l

private theorem start_spin (t z : K) :
    start p b m e (l + (spin t z).shift e) = slide t z (start p b m e l) := by
  simp only [start, Table.origin, depth]
  ext i
  fin_cases i <;> simp [slide, shift, offset]
  all_goals cases e <;> simp only [Wing.sign] <;> karith

private def wrapVec (k : Leg) : K4 := ![0, 0, 0, wrap k]

private theorem start_reversal :
    start p b m (!e) l = T.Glide.flip (start p b m e l) + wrapVec (m.leg e) := by
  ext i
  fin_cases i <;> simp [start, Table.origin, T.Glide.flip, wrapVec, opp]
  rw [← Leg.rev_leg]
  karith [wrap_sum (m.leg e)]

private theorem wrap_deck (k : Leg) : T.Glide.Deck (wrapVec k) := by
  refine ⟨rfl, ?_, rfl, ?_⟩
  · change Turn 0
    simp [Turn]
  · change Turn (wrap k)
    have h : 2 * K.pi ≠ 0 := (mul_pos (by norm_num) K.pi_pos).ne'
    cases k <;> simp [Turn, wrap, div_self h]

private def stationaryRay (s : K) : K4 :=
  b.chart (p.track b e (m.leg e).hinge (l, s))

end

/- Pilot symmetry lemmas -/

section
variable {b : Ann K} {u : ℝ} (h : b.Regular u) (p : Table K)
  (m : Model) (e : Bool) {l : Launch K} (hl : b.Near (-l 2))

include h hl

omit h hl in
private theorem repack (x : K4) {a b} (ha : a = x 2) (hb : b = x 3) :
    ![x 0, x 1, a, b] = x := by
  rw [ha, hb]
  ext i
  fin_cases i <;> rfl

omit hl in
private theorem chart_deck {q v} (hq : q ∈ b.band) (hd : T.Glide.Deck v) :
    b.chart (q + v) = b.chart q := by
  have g : q + v ∈ b.band := by
    change b.Wide ((q + v) 2)
    rwa [Pi.add_apply, hd.2.2.1, add_zero]
  rwa [h.chart_eq g hq, add_sub_cancel_left]

private theorem ray (s : K) :
    stationaryRay p b m e l s = b.chart (b.advance (start p b m e l, Wing.sign e * s)) := by
  let q := start p b m e l
  have nq : b.Near (q 2) := hl
  exact congrArg b.chart (repack _ (h.advance_p nq _).symm (h.advance_s nq _).symm)

private theorem line_zero :
    stationaryRay p b m e l 0 = b.chart (start p b m e l) := by
  rw [ray h _ _ _ hl, mul_zero, h.advance_zero]
  exact hl

omit hl in
private theorem advance_mirror {q v} (nq : b.Near (q 2)) (t) (hd : T.Glide.Deck v) :
    b.chart (b.advance (T.Glide.flip q + v, -t)) =
      AxK.rev (b.chart (b.advance (q, t))) := by
  have ng : b.Near (T.Glide.flip q 2) := nq
  have hb : b.advance (q, t) ∈ b.band := h.near_wide (h.advance_near nq _)
  rw [h.advance_deck ng _ hd, h.advance_flip nq,
    chart_deck h (q := T.Glide.flip (b.advance (q, t))) hb hd, h.chart_flip hb]

private theorem line_symmetry (s : K) :
    stationaryRay p b m (c.wing e) (l + c.shift e) s =
      c.iso.pos (stationaryRay p b m e l s) := by
  have hl' : b.Near (-(l + c.shift e) 2) := by simpa only [Pi.add_apply, height, add_zero]
  rw [ray h _ _ _ hl', ray h _ _ _ hl]
  let q := start p b m e l
  have nq : b.Near (q 2) := hl
  cases c with
  | spin t z =>
    rw [show (spin t z).wing e = e by simp [wing, flip], iso, Iso.pos_az_eq,
      start_spin, h.advance_slide nq]
    exact h.chart_slide (h.near_wide (h.advance_near nq _)) ..
  | reversal =>
    rw [show reversal.wing e = !e by simp [wing, flip], iso, Iso.pos_rev,
      show reversal.shift e = 0 by rfl, add_zero, start_reversal, opp, neg_mul]
    exact advance_mirror h nq _ (wrap_deck _)

private theorem tangent [ArcTheory] :
    HasDifZ (stationaryRay p b m e l) 0 1
      ((Wing.sign e : K) • difZ b.chart (start p b m e l) (b.vel (start p b m e l))) := by
  let q := start p b m e l
  have nq : b.Near (q 2) := hl
  have hp := (h.advance_curve nq 0).comp
    (h.pilot_chart (h.near_wide (h.advance_near nq 0)))
  rw [h.advance_zero nq] at hp
  apply (hp.dir_smul (Wing.sign e)).congr_line
  exact .of_forall fun t => by
    rw [ray h _ _ _ hl]
    simp only [zero_add, smul_eq_mul, mul_one]
    rw [mul_comm t]

end
end Cue

open Cue

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap]
  [FlightTheory] [Cinema]

namespace StageReady

variable {h : Hall K} {dw : ℝ} (r : StageReady h dw)
  (m : Model) (c : Cue) (e : Bool)
include r

private theorem initial [ArcTheory] {l} (hl : Base h l) :
    let p := Table.of h m
    let f := stationaryRay p h.ann m e l
    f 0 = p.q e l ∧ HasDifZ f 0 1 (p.lead e l) := by
  dsimp only
  rw [(r.op m).clipped.q _ _ hl, (r.op m).clipped.lead _ _ hl]
  exact ⟨line_zero r.reg _ _ _ (r.near hl), tangent r.reg _ _ _ (r.near hl)⟩

private theorem cart (l s) :
    (view h m e (l, s)).cart h.ann = stationaryRay (Table.of h m) h.ann m e l s := by
  let q := (Table.of h m).track h.ann e (m.leg e).hinge (l, s)
  change h.ann.chart (h.ann.pocket (view h m e (l, s)).q) = h.ann.chart q
  have hp : (view h m e (l, s)).q = h.ann.unpocket q := by
    let k := m.leg e
    exact repack (h.ann.unpocket q) (a := level h.ann l)
      (b := h.ann.a * (k.hinge + Wing.sign e * s)) rfl (mul_comm _ _)
  rw [hp, r.reg.pocket_unpocket]

/-- The shifted wing has exactly transformed launch. No agreement
of metrics needed for this. -/
theorem launch [ArcTheory] (F : K → K) (g g' : Background K)
    {l} (hl : Base h l) :
    let p := Table.of h m
    let d := p.guide h.ann g e F
    let d' := p.guide h.ann g' (c.wing e) F
    d'.q (l + c.shift e) = c.iso.pos (d.q l) ∧
    d'.lead (l + c.shift e) = c.iso.m *ᵥ d.lead l ∧
    d'.j (l + c.shift e) = d.j l := by
  have hl' : Base h (l + c.shift e) := by rwa [Base, c.depth]
  intro p d d'
  let f := stationaryRay p h.ann m e l
  have hf :
      stationaryRay p h.ann m (c.wing e) (l + c.shift e) =
        fun s => c.iso.pos (f s) := funext (line_symmetry c r.reg p m e (r.near hl))
  obtain ⟨x, dx⟩ := r.initial m e hl
  obtain ⟨y, dy⟩ := r.initial m (c.wing e) hl'
  rw [hf] at y dy
  refine ⟨y.symm.trans (congrArg _ x), dy.uniq ?_, ?_⟩
  · exact ((dx.linear (c.iso.m.mulVecLin)).add (.const c.iso.a)).congr_value (add_zero _)
  · simp only [d', d, Table.guide, c.depth]

private theorem frame_symmetry {l s} (hz : (view h m e (l, s)).Good h) :
    let v := view h m e (l, s)
    let u := view h m (c.wing e) (l + c.shift e, s)
    u.Good h ∧ u.x = v.x ∧ u.margin h.ann = v.margin h.ann ∧
    u.cart h.ann = c.iso.pos (v.cart h.ann) := by
  intro v u
  have x : u.x = v.x := c.depth ..
  have y : u.margin h.ann = v.margin h.ann := arc ..
  refine ⟨?_, x, y, ?_⟩
  · rwa [View.Good, x, y]
  · rw [r.cart, r.cart]
    exact line_symmetry c r.reg _ m e (r.near (r.base hz)) s

theorem level_eq (x) : h.level (c.iso.pos x) = h.level x := by
  simp only [Hall.level, Ann.level]
  cases c with
  | spin => rw [iso, Iso.pos_az_eq, r.reg.pitch_time, r.reg.pitch_rot]
  | reversal => rw [iso, Iso.pos_rev, r.reg.pitch_rev]

end StageReady

/-! ## Localizing -/

section
omit [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]

theorem lim_depth (b : Ann K) (l : Launch K) :
    LimZ (nhdsZ l) (level b) (level b l) :=
  (LimZ.const b.a).mul ((LimZ.id.apply 2).neg.sub (.const b.pdag))

end

namespace StageReady
variable {h : Hall K} {dw : ℝ} (r : StageReady h dw)
include r

theorem level_price {x y : K4} {p : ℝ} (g : Price p (y - x)) :
    Price (p - dw * s 602) (h.level y - h.level x) := by
  have ha : Price 0 h.ann.a := Price.one.of_abs_le (by
    rw [abs_of_pos r.pos, abs_one]
    exact r.reg.a_le)
  unfold Hall.level Ann.level Ann.x
  rw [← mul_sub, sub_sub_sub_cancel_right]
  simpa only [zero_add] using ha.mul (r.reg.toRegular.pitch_price_sub g)

theorem level_lim (x) : LimZ (nhdsZ x) h.level (h.level x) := by
  intro p
  filter_upwards [eventually_high_nhdsZ (p + dw * s 602)] with y hy
  simpa only [add_sub_cancel_right] using r.level_price hy.price

theorem room {l} (hl : |level h.ann l| ≤ 2 * tip h) :
    ∀ᶠ l' in nhdsZ l, Base h l' :=
  (Spine.pilot_abs_lt (lim_depth h.ann l)
    (hl.trans_lt (show 2 * tip h < 5 * tip h by karith [r.tip_pos]))).mono fun _ h => h.le

end StageReady

/-! ## Playback

Use Cinema to identify observations with unit guides along
the path from launch. Then use geodesic locality. -/

section
omit [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]

private theorem iso_det (i : Iso) : i.m.det ≠ 0 := by
  have g := congrArg Matrix.det i.orth
  rw [Matrix.det_mul, Matrix.det_one] at g
  exact right_ne_zero_of_mul (g.symm ▸ one_ne_zero)

private theorem iso_price (i : Iso) : Price 0 i.m := by
  intro a b
  refine Price.one.of_abs_le ?_
  have f : ∑ k, i.m k b * i.m k b = 1 := by
    change (i.mᵀ * i.m) b b = 1
    rw [i.orth, Matrix.one_apply_eq]
  have u : i.m a b * i.m a b ≤ 1 :=
    f ▸ Finset.single_le_sum (f := fun k => i.m k b * i.m k b)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ a)
  exact sq_le_sq.mp (by karith [u])

private theorem nom (i : Iso) {g g' : Background K}
    (hm : NomMatch i Set.univ g g') (x) :
    g x = i.mᵀ * g' (i.pos x) * i.m := by
  rw [hm (Set.mem_univ x), mul_assoc i.mᵀ, mul_assoc, i.orth,
    mul_one, ← mul_assoc, i.orth, one_mul]

end

namespace StageReady

variable {h : Hall K} {dw : ℝ} (r : StageReady h dw)
  {w w' : ℝ} {g g' : Background K} {m : Model} {e : Bool} {z : Coord K}
include r

private theorem as_view (a : Reel h dw w g) {v} (hv : v.Good h) :
    ∃ m e z, v = view h m e z :=
  ⟨_, _, _, ((r.studio.circuit a ..).cast_entry (r.span hv) v.leg.runs.symm).symm⟩

private theorem fare_nonneg : 0 ≤ fare dw :=
  mul_nonneg r.nonneg (Nat.cast_nonneg _)

private theorem unit_ok (a : Reel h dw w g) (hz : (view h m e z).Good h)
    {w' : ℝ} (hw : w ≤ w') :
    ((Table.of h m).unit h e g).Ready w' (scale h) z := by
  refine ((r.op m).shoot e (F := 1) ?_).ready
  have p := a.fare.trans hw
  refine ⟨p, r.base hz, (r.time hz).trans (by norm_num), ?_, ?_, ?_⟩
  · exact ⟨⟨a.width.lifts, fun x => (a.width.hol x).mono (disc_anti hw)⟩, a.symm, a.drift⟩
  · have u : 0 ≤ w' / 10 := by karith [r.fare_nonneg, p]
    exact FairZ.const u (Price.one.mono (neg_nonpos.mpr u))
  · change 1 ∈ Set.Icc (0.9 : K) 1.1
    constructor <;> norm_num

theorem obs (a : Reel h dw w g) (hz : (view h m e z).Good h) :
    ((Table.of h m).unit h e g).Z z = observed h g (view h m e z) :=
  (r.studio.shadow a m e z hz).symm

/-- Prefix observation as the bend to some yaw on the path
(returning also the view, for tracking stationary depth). -/
theorem segment (a : Reel h dw w g) (hz : (view h m e z).Good h)
    {s} (hs : s ∈ Set.uIcc 0 z.2) :
    let v := view h m e z
    let d := (Table.of h m).unit h e g
    ∃ y ∈ v.path h,
      let u := v.bend h.ann y
      u.Good h ∧ u.x = v.x ∧ d.Z (z.1, s) = observed h g u := by
  intro v d
  let u := view h m e (z.1, s)
  have hu : u.Good h := r.prefix_view hz hs
  have eq : u = v.bend h.ann u.Y :=
    (r.studio.circuit a m e).bend (r.span hz) s
  refine ⟨u.Y, view_path hs, ?_⟩
  rw [← eq]
  exact ⟨hu, view_x_time z s, r.obs a hu⟩

/-- Path condition allowing change of frame. -/
private def Plays (h : Hall K) (i : Iso) (g g' : Background K) (v : View) : Prop :=
  ∀ y ∈ v.path h,
    ∀ᶠ x in nhdsZ (observed h g (v.bend h.ann y)),
      g x = i.mᵀ * g' (i.pos x) * i.m

variable [ArcTheory]

private theorem compatible (a : Reel h dw w g) (hz : (view h m e z).Good h)
    (c : Cue) (plays : Plays h c.iso g g' (view h m e z)) (hw : 0 ≤ w') :
    Motion.Match ⟨c.iso.m, c.iso.a⟩ w'
      ((Table.of h m).unit h e g) ((Table.of h m).unit h (c.wing e) g')
      z (c.shift e) := by
  refine ⟨iso_det _, (iso_price _).mono (neg_nonpos.mpr hw), ?_, ?_⟩
  · have hr : |level h.ann z.1| ≤ 2 * tip h := hz.1
    obtain ⟨p, hp⟩ := mem_nhdsZ.mp (r.room hr)
    exact ⟨p, fun _ hl => r.launch m c e 1 g g' (hp hl)⟩
  · intro t ht
    have hs : z.2 * t ∈ Set.uIcc 0 z.2 := by
      have ht' : t ∈ Set.uIcc 0 1 := by rwa [Set.uIcc_of_le zero_le_one]
      simpa only [mul_zero, mul_one] using uIcc_mul ht' z.2
    obtain ⟨y, hy, _, _, eq⟩ := r.segment a hz hs
    rw [eq]
    obtain ⟨p, hp⟩ := mem_nhdsZ.mp (plays y hy)
    exact ⟨p, fun _ hx => hp hx⟩

variable [Geod.Theory]

private theorem playback (a : Reel h dw w g) (b : Reel h dw w' g')
    (hz : (view h m e z).Good h) (c : Cue)
    (plays : Plays h c.iso g g' (view h m e z)) :
    observed h g' (view h m (c.wing e) (z.1 + c.shift e, z.2)) =
      c.iso.pos (observed h g (view h m e z)) := by
  have hg := (r.frame_symmetry m c e hz).1
  rw [← r.obs b hg, ← r.obs a hz]
  have sum : z + (c.shift e, 0) = (z.1 + c.shift e, z.2) :=
    Prod.ext rfl (add_zero z.2)
  rw [← sum]
  have hw : 0 ≤ max w w' :=
    le_max_of_le_left (by karith [a.fare, r.fare_nonneg])
  have eq := MatchAPI.ride (r.compatible a hz c plays hw)
    (r.unit_ok a hz (le_max_left ..))
    (r.unit_ok b (by rw [sum]; exact hg) (le_max_right ..))
    z mem_disc_self
  exact congrArg Prod.fst eq

private theorem match_path (a : Reel h dw w g) (b : Reel h dw w' g')
    {v : View} (hv : v.Good h) (p : Along h g g' v) :
    observed h g v = observed h g' v := by
  obtain ⟨m, e, z, rfl⟩ := r.as_view a hv
  have plays : Plays h .ident g g' (view h m e z) := by
    intro y hy
    exact (p y hy).mono fun x eq => by simp [eq]
  have zero : (Cue.spin 0 0).shift e = 0 := by
    ext i; fin_cases i <;> simp [shift, offset]
  have id : (spin 0 0).iso = .ident := Iso.az_zero
  rw [← id] at plays
  simpa [zero, wing, Cue.flip, id] using
    (r.playback a b hv (.spin 0 0) plays).symm

theorem palace : Palace h dw where
  flight := r.flight
  camera := r.film
  replay a b := by
    refine ⟨fun {_} => r.match_path a b, ?_⟩
    intro flip i hi hm v hv
    obtain ⟨c, rfl, rfl⟩ : ∃ c : Cue, c.flip = flip ∧ c.iso = i := by
      cases flip
      · simp only [Bool.false_eq_true, ↓reduceIte] at hi
        obtain ⟨t, z, rfl⟩ := hi
        exact ⟨.spin t z, rfl, rfl⟩
      · exact ⟨.reversal, rfl, (show i = .rev from hi).symm⟩
    obtain ⟨m, e, z, rfl⟩ := r.as_view a hv
    obtain ⟨hg, hx, hy, hp⟩ := r.frame_symmetry m c e hv
    exact ⟨_, hg, c.leg m e, hx, hy, hp,
      r.playback a b hv c (fun _ _ => .of_forall (nom _ hm))⟩

end StageReady
end Replay

/-!
## Echoes for bare glider pencils

On top of the replay for unit guides, exact displacement and
symmetry laws for the optical strips, still without paint. See
the launch strip construction of ADS rgeo. The same
wheel grid and slip control phase in all crops, and shifts in
the Killing directions are just translations (no derivatives
needed on the wheel side).
-/

open Strip

variable [Request] [Design] [Forecast] [Block]
  [T.Ridge] [Loop] [Cap] [FlightTheory]

section
variable [Zoom] [Spindle]

/-- On a well-defined strip. We can use the phase identities
even out to this radius. -/
abbrev Post (a : Take) (l : Launch K) (c : K) :=
  spindleGuard a 46 (level a.b.hall.ann l) c

namespace Tuning
variable {a : Take} (q : Cut a) {l u : Launch K} {c x : K}
  (e : Bool) (v : K)
include q

local notation "W" => wheel a.b
local notation "H" => a.b.hall
local notation "A" => a.b.hall.ann
local notation "F" => spindleBare a e v
local notation "I₀" => Wheel.ink (wheel a.b) a.color

theorem post {r : K} (h : spindleGuard a r (level A l) c)
    (hr : r ≤ 46) : Post a l c :=
  Tape.Guard.mono h q.phase.good hr

theorem tilt (h : spindleGuard a 46 x c) :
    (W).tilt A a.crop a.color x =
      (I₀).slip c / ((I₀).time c + slope A x * (I₀).axial) :=
  (eq_div_iff (q.phase.den_pos (Tape.Guard.mono h q.phase.good (by norm_num))).ne').mpr
    (q.phase.field h).2.2

theorem tile (h : Post a l c) :
    (F).fringe.tile l = (W).grid a.color c l := by
  rw [q.fringe]
  exact congrArg (fun t => (I₀).axial * l 0 + t * l 1) (q.phase.field h).1

theorem theta (h : Post a l c) :
    (F).shot.theta l = (W).grid a.color c l / a.tau := by
  change (F).fringe.tile l / (F).tau = _
  rw [tile q _ _ h, q.tau]

theorem base (h : Post a l c) :
    (F).fringe.base l = -(I₀).slip c * l 1 := by
  rw [q.fringe]
  exact congrArg (fun t => -t * l 1) (q.phase.field h).2.1

theorem repeat_theta (h : Post a l c) (z)
    (hz : Turn (z 0)) (ht : Turn (z 1)) :
    IntK ((W).grid a.color c z / a.tau) :=
  (q.periods h.1 h.2.1).tile z hz ht

omit q [T.Ridge] [Loop] [Cap] [FlightTheory] in
theorem neighborhood (h : Post a l c) :
    ∀ᶠ l' in nhdsZ l, Post a l' c := by
  have lim := (LimZ.const (100 : K)).mul ((lim_depth A l).sub (.const c))
  exact (Spine.pilot_abs_lt lim h.2.2).mono fun _ hy => ⟨h.1, h.2.1, hy⟩

variable (e' : Bool) (v' : K)
local notation "G" => spindleBare a e' v'

theorem knit_slope (l u d) :
    (G).knit (u + d) - (G).knit u =
    (F).knit (l + d) - (F).knit l := by
  simp only [q.knit, Matrix.mulVec_add, add_sub_cancel_left]

/-- Integrality of all phases. -/
theorem phases (h : Post a l c) {Δ : Launch K} (hΔ : Δ 2 = 0)
    (ht : ∀ i, Turn (Δ i)) :
    (F).Repeat a.ratio G l (l + Δ) := by
  have eq : level A (l + Δ) = level A l := by simp [level, hΔ]
  have h' : Post a (l + Δ) c := by rw [Post, eq]; exact h
  refine ⟨?_, fun j => ?_, ?_⟩
  · rw [theta q _ _ h', theta q _ _ h, Wheel.grid_add, add_div, add_sub_cancel_left]
    exact repeat_theta q h _ (ht _) (ht _)
  · rw [q.knit, q.knit, Matrix.mulVec_add, Pi.add_apply, add_sub_cancel_left]
    exact q.mesh _ ht _
  · simp only [base q _ _ h', base q _ _ h, q.fine, Pi.zero_apply, add_zero, Pi.add_apply]
    convert ((q.periods h.1 h.2.1).base (ht 1)).neg using 1
    karith

theorem fringe_match (h : Post a l c) {Δ : Launch K} (hΔ : Δ 2 = 0) :
    (F).fringe.Match (G).fringe l Δ := by
  have eq u : level A (u + Δ) = level A u := by simp [level, hΔ]
  have shifted {u} (hu : Post a u c) : Post a (u + Δ) c := by rw [Post, eq]; exact hu
  obtain ⟨p, hp⟩ := mem_nhdsZ.mp (neighborhood h)
  refine ⟨p, ?_⟩
  intro u hu
  have g : Post a u c := hp hu
  simp only [Fringe.probe, tile q _ _ h, tile q _ _ g,
    tile q _ _ (shifted h), tile q _ _ (shifted g),
    base q _ _ h, base q _ _ g, base q _ _ (shifted h), base q _ _ (shifted g),
    Wheel.grid_add, Pi.add_apply, mul_add, add_sub_add_right_eq_sub]
  simp only [q.fringe, Wheel.fringe, eq, Pi.zero_apply]

variable [Cinema] [ArcTheory]

/-- Complete launch comparison. -/
theorem echo {dw} (r : StageReady H dw)
    (cue : Cue) (h : Post a l c) (hl : Base H l) :
    (F).EchoLaunch cue.iso (spindleBare a (cue.wing e) v') l (l + cue.shift e) := by
  have hr := r.launch (model a.color) cue e (spindleGain a) (a.b.nom v) (a.b.nom v') hl
  constructor
  · rw [q.guide, q.guide]
    exact hr.1
  · rw [q.guide, q.guide]
    exact hr.2.1
  · rw [q.guide, q.guide]
    exact hr.2.2
  · simp only [q.q]
  · simp only [q.p]
  · rw [add_sub_cancel_left]; exact fringe_match q _ _ _ _ h (cue.height e)
  · exact .of_forall fun _ => knit_slope q ..
  · simp [q.fine]

end Tuning

/-! ## Rerunning through different crops -/

namespace Sync

variable {a b : Take}
  (q : Cut a) (q' : Cut b) (h : a.Same b) {x c : K} {l : Launch K}

omit [T.Ridge] [Loop] [Cap] [FlightTheory] in
theorem knob (h : a.Same b) : spindleKnobs a = spindleKnobs b := by
  rw [spindleKnobs, spindleKnobs, knobs, knobs, h.color, h.ticket]

omit [T.Ridge] [Loop] [Cap] [FlightTheory] in
theorem wheel_eq (h : a.Same b) : wheel a.b = wheel b.b := by
  rw [wheel, wheel, h.ticket]

omit [Spindle] in
theorem table (h : a.Same b) : spindleTable a = spindleTable b := by
  rw [spindleTable, spindleTable, h.color, h.ticket]

include q q' h

theorem tilt (ha : spindleGuard a 46 x c) (hb : spindleGuard b 46 x c) :
    (wheel a.b).tilt a.b.hall.ann a.crop a.color x =
      (wheel b.b).tilt b.b.hall.ann b.crop b.color x := by
  rw [Tuning.tilt q ha, Tuning.tilt q' hb, wheel_eq h, h.ticket, h.color]

theorem gain (ha : spindleGuard a 46 x c) (hb : spindleGuard b 46 x c) :
    spindleGain a x = spindleGain b x := by
  rw [q.gain, q'.gain, Wheel.gain, Wheel.gain,
    tilt q q' h ha hb, wheel_eq h, h.color, table h]

theorem twin (ha : Post a l c) (hb : Post b l c) (e : Bool) (v v' : K) :
    (spindleBare a e v).Twin (spindleBare b e v') l := by
  have hb' : spindleGuard b 46 (level a.b.hall.ann l) c := h.ticket.symm ▸ hb
  constructor
  · rw [q.guide, q'.guide]
    change (spindleTable a).q e l = (spindleTable b).q e l
    rw [table h]
  · rw [q.guide, q'.guide]
    change (spindleTable a).lead e l = (spindleTable b).lead e l
    rw [table h]
  · rw [q.guide, q'.guide]
    simp only [spindleGuide, Table.guide]
    rw [gain q q' h ha hb', table h, h.ticket]
  · rw [Tuning.tile q _ _ ha, Tuning.tile q' _ _ hb, wheel_eq h, h.color]
  · rw [Tuning.base q _ _ ha, Tuning.base q' _ _ hb, wheel_eq h, h.color]
  · rw [q.fringe, q'.fringe]
    simp only [Wheel.fringe]
    rw [tilt q q' h ha hb', h.ticket]
  · simp only [q.fringe, q'.fringe, Wheel.fringe]
  · simp only [q.fringe, q'.fringe, Wheel.fringe]
  · rw [q.q, q'.q, knob h]
  · rw [q.p, q'.p, knob h]
  · rw [q.knit, q'.knit, knob h]
  · rw [q.fine, q'.fine]

end Sync

end

/-! ## Installing the stage -/

open Silo

variable [Cinema]

section
variable [Aperture] [Vista] [Bell] [Rider] [PiecerAll]
variable [T.Bridge.Outlook] [Geod.RoundTheory] [Margin] [Province.Trust] [Chest]
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

theorem ready {p : Province} (hp : p.OK) : StageReady p.hall Calendar.dw := by
  have d := hp.depot
  have hs : p.hall.d ≤ 1 / 2 := d.d_small.trans (by norm_num)
  have pow {m n} (h : m ≤ n) : p.hall.d ^ n ≤ p.hall.d ^ m :=
    pow_le_pow_of_le_one d.d_pos.le (hs.trans (by norm_num)) h
  exact {
    flight := (Chest.reserves hp).flight
    film := (Chest.reserves hp).camera
    nonneg := Calendar.dw_nonneg
    d_pos := d.d_pos
    small := hs
    tip_le := pow ((Slot.lt_step _).le.trans (s_step (by decide) (by decide) (by decide)))
    length := by
      have h : gap p.hall ≤ p.hall.d ^ s 603 :=
        pow ((Slot.lt_step _).le.trans (s_step (by decide) (by decide) (by decide)))
      karith [h, d.quiet]
  }

theorem set_stage {p : Province} {i b w} (hp : p.OK) (ev : Event p i b w) :
    StageReady b.hall Calendar.dw := ev.hall.symm ▸ ready hp

end

/-! ## Repeating after a longitude turn -/

namespace Tuning
variable [Zoom]

section
omit [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]

private theorem iso_turn {z} (h : Turn z) : Iso.az 0 z = .ident := by
  have hp := IntK.wave_eq_one h
  have nz : 2 * K.pi ≠ 0 := (mul_pos (by norm_num) K.pi_pos).ne'
  rw [KC.wave, mul_div_cancel₀ _ nz] at hp
  have cos : z.cos = 1 := by simpa using congrArg KC.re hp
  have sin : z.sin = 0 := by simpa using congrArg KC.im hp
  rw [← Iso.az_zero]
  apply Iso.ext
  · rw [Iso.m_az, Iso.m_az, Iso.azMat, Iso.azMat, cos, sin, K.cos_zero, K.sin_zero]
  · rfl

private theorem turn_move (e : Bool) {u : Launch K} (h₂ : u 2 = 0)
    (h₁ : u 1 = 0) (h₀ : Turn (u 0)) :
    ∃ c : Cue, c.iso = .ident ∧ c.wing e = e ∧ c.shift e = u := by
  cases e
  · refine ⟨.spin 0 (u 0), iso_turn h₀, rfl, ?_⟩
    ext i; fin_cases i <;> simp [Cue.shift, offset, Wing.sign, h₂, h₁]
  · have g : Turn (-u 0) := by rw [Turn, neg_div]; exact IntK.neg h₀
    refine ⟨.spin 0 (-u 0), iso_turn g, rfl, ?_⟩
    ext i; fin_cases i <;> simp [Cue.shift, offset, Wing.sign, h₂, h₁]

end

variable [Spindle] {a : Take} (q : Cut a) {l : Launch K} {c : K}
  (e : Bool) (v : K)
include q

theorem dub [ArcTheory] {dw} (r : StageReady a.b.hall dw) (h : Post a l c)
    (hx : |level a.b.hall.ann l| ≤ 2 * tip a.b.hall) (l' : Launch K)
    (h₂ : l 2 = l' 2) (h₁ : l 1 = l' 1) (h₀ : Turn (l 0 - l' 0)) (t : Toll) :
    Half.Dub (spindleGear a t) (spindleBare a e v) l l' := by
  let u := l' - l
  have u₂ : u 2 = 0 := sub_eq_zero.mpr h₂.symm
  have u₁ : u 1 = 0 := sub_eq_zero.mpr h₁.symm
  have u₀ : Turn (u 0) := by
    rw [Turn, show u 0 = -(l 0 - l' 0) from (neg_sub ..).symm, neg_div]
    exact IntK.neg h₀
  have du (i) : Turn (u i) := by
    fin_cases i
    · exact u₀
    · change Turn (u 1); simp [u₁, Turn]
    · change Turn (u 2); simp [u₂, Turn]
  have ph := phases q e v e v h u₂ du
  rw [show l + u = l' from add_sub_cancel ..] at ph
  constructor
  · obtain ⟨cue, id, wing, shift⟩ := turn_move e u₂ u₁ u₀
    obtain ⟨p, g⟩ := mem_nhdsZ.mp (r.room hx)
    refine ⟨p, fun x hx => ?_⟩
    rw [q.guide]
    have start := r.launch (model a.color) cue e (spindleGain a)
      (a.b.nom v) (a.b.nom v) (g hx)
    dsimp only at start
    rw [wing, shift, id, Iso.pos_ident, Iso.m_ident, Matrix.one_mulVec] at start
    exact start
  · exact fringe_match q e v e v h u₂
  · rw [q.q, q.q]
  · rw [q.p, q.p]
  · rw [← neg_sub]; exact ph.theta.neg
  · intro i; rw [← neg_sub]; exact (ph.knit i).neg
  · rw [← neg_sub]; exact ph.mask.neg
  · intro d _
    exact knit_slope q ..
  · simp [q.fine]

end Tuning

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Gang
