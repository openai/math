module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Encore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlideGarter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.ArmorQuietClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlacierChock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEmber
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# A price gauge for glider footprints

We will use width in two variables:
* depth x, relative width at a strip;
* Y (or wing clock t), ordinary width.

The ingredients here are the circuit inverse in viewing
coordinates, paint and strip prices. We record estimates for changes
of footprint and for evaluating the corresponding labels (see
`Gauge.packet` for lifting with an anchor; `Scan` probes the
Mainsail/Keel criteria).

With painted and playable pencils in quiet water we get to read
a probe in any frame, or a position in view coordinates. This will
let us pin a slope coordinate or velocity before varying the observer.
`Reef` and `reef` collect inputs from a valid take of the relay.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith RealArith
open ZoomCalc DSL T.Glide Stage Silo

theorem abs_sign_quiet [Zoom] (e) : |(Wing.sign e : K)| = 1 := by
  cases e <;> simp [Wing.sign]

theorem sign_exact [Zoom] (e) : ExactPrice 0 (Wing.sign e : K) := by
  cases e
  · exact ExactPrice.one
  · exact ExactPrice.one.neg

theorem comparable [Zoom] {x y : K} {X : ℝ} (p : ExactPrice X x) (hx : 0 < x)
    (le : x ≤ 2 * y) (ge : y ≤ 2 * x) : ExactPrice X y := by
  have py : 0 < y := by karith [hx, le]
  refine ⟨?_, ?_⟩
  · exact (((Price.ofNat 2).mul p.price).mono (by simp)).of_abs_le
      (by rw [abs_of_pos py]; exact ge.trans (le_abs_self _))
  · exact fun h => p.low ((((Price.ofNat 2).mul_high h).mono (by simp)).of_abs_le
      (by rw [abs_of_pos hx]; exact le.trans (le_abs_self _)))

variable [Request] [Design] [Forecast] [Block] [Zoom]

/-- Angular cost unit. -/
def due (a : Take) : ℝ := a.b.slip.dialPrices.Δ

def leg (a : Take) (e : Bool) := (model a.color).leg e

variable (a : Take)

local notation "j" => a.b.hall
local notation "b" => a.b.hall.ann

section GaugeSection
variable [Spindle] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] [PiecerAll] [Show]

abbrev time (a : Take) (e : Bool) := (drum a).time a.b.hall a.color e

abbrev angle (a : Take) (e : Bool) := (drum a).angle a.b.hall a.color e

abbrev entry (a : Take) (e : Bool) :=
  Table.entry a.b.hall (model a.color) (spindleTable a) e

abbrev addr (a : Take) (e : Bool) := (drum a).address a.b.hall a.color e

/-- Dimension data for operations in this sea. -/
structure Sea (dw : ℝ) : Prop where
  width : dw * s 625 ≤ due a
  price : Price (-(due a)) (tax j)
  nonneg : 0 ≤ due a
  axis : 0 < (b).a
  low : Low (due a) (b).a
  reg : (b).Regular (due a)
  budget : 0 < allowance j
  room : 10 * a.b.slip.dial.Δ < gap j
  short_tip : tip j ≤ 1
  diam_pos : 0 < a.b.slip.dial.Hdiam
  depthBase : 0 < a.b.slip.dial.a
  pay : Price (-0.1 * due a) (allowance j)

/-- Estimates and circuit facts in the due price scale. -/
structure Gauge (P : Paint) (dw : ℝ) : Prop extends Illuminated a P, Sea a dw where
  cut : Cut a
  circuit (e) : Circuit j (model a.color) (spindleTable a) e dw
  spray : Spray j a.b.slip.dial

namespace Gauge
variable {a} {P : Paint} {dw : ℝ} (h : Gauge a P dw)
variable {x y Y c : K} {X p : ℝ} {e : Bool}

include h

theorem vol (x : K) : ExactPrice 0 ((drum a).gain x) := by
  rw [h.gain]
  obtain ⟨s, t⟩ := h.cut.range x
  exact comparable .one one_pos (by karith [s]) (by karith [t])

theorem nz (x : K) : (drum a).gain x ≠ 0 := (h.vol x).low.ne_zero

theorem grid : (tape a.b a.crop).Good := h.cut.shelves.good _

theorem duty (g : spindleGuard a 45 x c) :
    0 < x ∧ x ≤ 2 * c ∧ c ≤ 2 * x := by
  have g' : spindleGuard a 49 x c := Strip.Tape.Guard.mono g h.grid (by norm_num)
  obtain ⟨l, r⟩ := (Strip.Tape.Guard.here g').size h.grid.toGood
  exact ⟨by karith [r, h.grid.post_pos g.1], l, r⟩

theorem center (g : spindleGuard a 45 x c) (hx : ExactPrice X x) :
    ExactPrice X c :=
  let ⟨l, r, s⟩ := h.duty g
  comparable hx l r s

theorem start (g : spindleGuard a 44 x c) : spindleGuard a 45 x c :=
  Strip.Tape.Guard.mono g h.grid (by norm_num)

theorem stays (g : spindleGuard a 44 x c) (hx : ExactPrice X x)
    (hy : High (X + 6 * due a) (y - x)) : spindleGuard a 45 y c := by
  apply Strip.Tape.Guard.shift g h.grid (by norm_num) (by norm_num)
  apply h.grid.fine hy
  rw [add_comm]
  refine Low.mul ?_ (hx.low.of_abs_le ?_)
  · change Low _ ((wheel a.b).tape a.crop).width
    rw [h.cut.shelves.width]
    exact (ExactPrice.pow (ExactPrice.mon (due a)) 6).low
  · rw [abs_of_pos (h.duty (h.start g)).1]
    exact (le_max_left ..).trans (le_abs_self _)

theorem speed (g : spindleGuard a 45 x c) (hx : ExactPrice X x) :
    Hol (drum a).gain (disc (X + 16 * due a) x) := by
  rw [h.gain]
  exact h.cut.speed g (h.center g hx).low

section Clock
variable {x' Y' t : K}

theorem elapsed {z} :
    time a e (frame a e z).x (frame a e z).Y = z.2 :=
  Drum.time_frame h.axis.ne' (h.nz _)

theorem frame_addr {v : View} (vs : v.Span j) (vk : v.leg = leg a e) :
    frame a e (addr a e v) = v :=
  (h.circuit e).frame_address vs vk (h.nz _)

theorem addr_frame {z} (vs : (frame a e z).Span j) :
    addr a e (frame a e z) = z :=
  (h.circuit e).address_frame vs (h.nz _)

theorem addr_time {v : View} (vs : v.Span j) (vk : v.leg = leg a e) :
    (addr a e v).2 = time a e v.x v.Y := by
  rw [← h.elapsed, h.frame_addr vs vk]

variable [ArcTheory]

theorem gain_moves (g : spindleGuard a 45 x c) (hx : ExactPrice X x) (hp : 16 * due a ≤ p)
    (dx : High (X + p) (x' - x)) :
    High (p - 16 * due a) ((drum a).gain x' - (drum a).gain x) :=
  ((h.speed g hx).high_sub_disc (fun _ _ => (h.vol _).price)
    (dx.mono (by gcongr)) mem_disc_self dx).mono (by rarith)

omit [ArcTheory] [Spindle] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] [PiecerAll] h in
theorem clock (x Y : K) :
    time a e x Y =
      ((Y - (b).a * (leg a e).hinge) * (Wing.sign e / (b).a)) / (drum a).gain x := by
  unfold time Drum.time Drum.tick leg
  rw [← div_div, ← mul_div_assoc]

omit [ArcTheory] in
theorem time_bound (y : |Y - (b).a * (leg a e).hinge| ≤ 2 * (b).a) :
    |time a e x Y| ≤ 4 := by
  have gain := (h.cut.range x).1
  have g : 0 < spindleGain a x := by karith [gain]
  rw [clock, h.gain, ← mul_div_assoc, abs_div, abs_div, abs_mul, abs_sign_quiet e, mul_one,
    abs_of_pos h.axis, abs_of_pos g, div_le_iff₀ g]
  exact ((div_le_iff₀ h.axis).mpr y).trans (by karith [gain])

omit [ArcTheory] in
theorem four {v : View} (vk : v.leg = leg a e) (m : 0 ≤ v.margin b) :
    |time a e v.x v.Y| ≤ 4 := by
  apply h.time_bound
  rw [← vk]
  exact h.spray.to_hinge m

theorem time_moves (g : spindleGuard a 45 x c) (hx : ExactPrice X x) (hp : 16 * due a ≤ p)
    (ht : |time a e x Y| ≤ 4)
    (dx : High (X + p) (x' - x)) (dy : High p (Y' - Y)) :
    High (p - 16 * due a) (time a e x' Y' - time a e x Y) := by
  have t : Price 0 (time a e x Y) :=
    (Price.ofNat 4).of_abs_le (ht.trans (le_abs_self _))
  let G := (drum a).gain
  let r := (Wing.sign e / (b).a : K)
  have eq (x Y) : time a e x Y * G x =
      (Y - (b).a * (leg a e).hinge) * r := by
    rw [clock, div_mul_cancel₀ _ (h.nz x)]
  have sub :
      (time a e x' Y' - time a e x Y) * G x' =
      (Y' - Y) * r - time a e x Y * (G x' - G x) := by
    rw [sub_mul, eq, mul_sub, eq]
    ring
  have rp : Price (-(due a)) r := by
    unfold r
    rw [div_eq_mul_inv]
    simpa using (sign_exact e).price.mul h.low.inv
  rw [← mul_div_cancel_right₀ (time a e x' Y' - _) (h.nz x'), sub, div_eq_mul_inv]
  have h1 := (dy.mul_price rp).mono (show p - 16 * due a ≤ _ by rarith [h.nonneg])
  have h2 := t.mul_high (h.gain_moves g hx hp dx)
  rw [zero_add] at h2
  exact ((h1.sub h2).mul_price (h.vol x').inv.price).mono (by simp)

omit [ArcTheory] in
theorem gain_arc (g : spindleGuard a 45 x c) (hx : ExactPrice X x) {u : K → K}
    (hu : Arc u) (dx : ∀ t ∈ delta, High (X + 16 * due a) (u t - x)) :
    Arc (fun t => (drum a).gain (u t)) :=
  h.speed g hx hu (fun _ ht => dx _ ht)

theorem time_arc (g : spindleGuard a 45 x c) (hx : ExactPrice X x) {u y : K → K}
    (hu : Arc u) (hy : Arc y) (dx : ∀ t ∈ delta, High (X + 16 * due a) (u t - x)) :
    Arc (fun t => time a e (u t) (y t)) := by
  simp only [clock]
  exact ((hy.sub (.const _)).mul (.const _)).div (h.gain_arc g hx hu dx)
    (fun _ _ => (h.vol _).price) (h.vol _).low

end Clock

section Footprint
variable [ArcTheory] [GenericTheory]

theorem addr_moves {v w : View}
    (vs : v.Span j) (vk : v.leg = leg a e)
    (ws : w.Span j) (wk : w.leg = leg a e)
    (g : spindleGuard a 45 v.x c) (hx : ExactPrice X v.x)
    (hp : 16 * due a ≤ p)
    (dx : High (X + p) (w.x - v.x)) (dq : High p (w.q - v.q)) :
    High (p - 16 * due a) (addr a e w - addr a e v) := by
  have k : High (p - due a) (entry a e w - entry a e v) := by
    rw [← Cart.high_size]
    refine ((h.price.mul_high (Cart.high_size.mpr dq)).mono (by rarith)).of_abs_le ?_
    rw [abs_of_nonneg (Cart.size_nonneg _)]
    exact ((h.circuit e).lip ws vs wk vk).trans (le_abs_self _)
  have dt : High (p - 16 * due a) ((addr a e w).2 - (addr a e v).2) := by
    rw [h.addr_time ws wk, h.addr_time vs vk]
    exact h.time_moves g hx hp (h.four vk vs.2.le) dx (dq.apply 3)
  exact (k.fst.mono (by rarith [h.nonneg])).pair dt

/-- Address widths for a footprint path, priced even at an arbitrary
reference view v (not necessarily the path center). -/
theorem addr_soft {u : K → View} {v : View}
    (vs : v.Span j) (vk : v.leg = leg a e)
    (sp : ∀ t ∈ delta, (u t).Span j) (uk : ∀ t ∈ delta, (u t).leg = leg a e)
    (g : spindleGuard a 45 v.x c) (hx : ExactPrice X v.x)
    (hp : 16 * due a ≤ p)
    (aq : Arc (fun t => (u t).q))
    (dx : ∀ t ∈ delta, High (X + p) ((u t).x - v.x))
    (dq : ∀ t ∈ delta, High p ((u t).q - v.q)) :
    Spark.Soft (p - 16 * due a) (fun t => addr a e (u t)) := by
  have aq' : Arc (fun t => entry a e ⟨leg a e, (u t).q⟩) :=
    (h.circuit e).entry_hol vs vk aq fun _ ht => (dq _ ht).mono (by rarith [hp, h.nonneg, h.width])
  have atime := h.time_arc (e := e) g hx (aq.apply 2) (aq.apply 3)
    (fun _ ht => (dx _ ht).mono (by gcongr))
  refine ⟨(aq'.fst.pair atime).congr ?_, ?_⟩
  · intro t ht
    refine Prod.ext ?_ (h.addr_time (sp t ht) (uk t ht)).symm
    dsimp
    rw [← uk t ht]
    rfl
  · have move t ht := h.addr_moves vs vk (sp t ht) (uk t ht) g hx hp (dx t ht) (dq t ht)
    exact fun _ ht => (move _ ht).sub_trans (move 0 zero_mem_delta).sub_symm

/-- Lifting a path with relative width, anchored to a framed launch. -/
theorem packet {v : K → View} {t : K} {b₀ : Coord K} {p' : ℝ}
    (ht : t ∈ delta) (anchor : v t = frame a e b₀) (framed : Framed a e b₀)
    (sp : ∀ t ∈ delta, (v t).Span j)
    (vk : ∀ t ∈ delta, (v t).leg = leg a e)
    (hp : 16 * due a ≤ p) (hp' : p' ≤ p - 16 * due a)
    (aq : Spark.Soft p (fun t => (v t).q))
    (rel : Spark.Moves p (fun u => (v u).x / (v t).x)) :
    ∃ z : Spark.Label, z t = b₀ ∧ Spark.Soft p' z ∧
      (∀ u ∈ delta, frame a e (z u) = v u) ∧
      ∃ c, ∀ u ∈ delta, spindleGuard a 45 (height a (z u)) c := by
  obtain ⟨-, c, _, g⟩ := framed
  have g : spindleGuard a 44 (v t).x c := anchor.symm ▸ g
  have xpos := (h.duty (h.start g)).1
  obtain ⟨X, hx⟩ := exists_exact xpos.ne'
  have dx : ∀ u ∈ delta, High (X + p) ((v u).x - (v t).x) := by
    intro u hu
    have R := hx.price.mul_high ((rel u hu).sub_trans (rel t ht).sub_symm)
    rw [← sub_div, mul_div_cancel₀ _ xpos.ne'] at R
    exact R
  have z := h.addr_soft (sp t ht) (vk t ht) sp vk (h.start g) hx hp aq.1 dx
    (fun u hu => (aq.2 u hu).sub_trans (aq.2 t ht).sub_symm)
  have et : addr a e (v t) = b₀ := by
    rw [anchor, h.addr_frame (anchor ▸ sp t ht)]
  have pose t ht := h.frame_addr (sp t ht) (vk t ht)
  refine ⟨_, et, ⟨z.1, fun u hu => (z.2 u hu).mono hp'⟩, pose, c, ?_⟩
  intro u hu
  change spindleGuard a 45 (frame a e (addr a e (v u))).x c
  rw [pose u hu]
  exact h.stays g hx ((dx u hu).mono (by rarith [hp, h.nonneg]))

end Footprint

section Color
variable {t t' x' : K}

theorem value (i z) : Price 0 (P i z) := by
  have ⟨l, r⟩ := h.oiled.range i z
  exact Price.one.of_abs_le (by rw [abs_of_nonneg l]; exact r.trans (le_abs_self _))

theorem stable (g : spindleGuard a 45 x c) (hx : ExactPrice X x) (ht : |t| ≤ 4) (i) :
    Hol (P i) (disc (X + 64 * due a) x ×ˢ disc (64 * due a) t) :=
  h.oiled.sturdy g (h.center g hx).low _ ht _

theorem change [ArcTheory] (g : spindleGuard a 45 x c) (hx : ExactPrice X x) (ht : |t| ≤ 4)
    (dx : High (X + 64 * due a) (x' - x)) (dt : High (64 * due a) (t' - t)) (i) :
    High 0 (P i (x', t') - P i (x, t)) := by
  have hol := h.stable g hx ht i
  have k : Hol (fun s => P i (s, t')) (disc (X + 64 * due a) x) :=
    hol.comp (Hol.id.pair (.const _)) fun _ hs => ⟨hs, dt⟩
  have l : Hol (fun s => P i (x, s)) (disc (64 * due a) t) :=
    hol.comp ((Hol.const _).pair Hol.id) fun _ hs => ⟨mem_disc_self, hs⟩
  apply High.sub_trans («b» := P i (x, t'))
  · simpa using k.high_sub_disc (fun _ _ => h.value _ _) dx mem_disc_self dx
  · simpa using l.high_sub_disc (fun _ _ => h.value _ _) dt mem_disc_self dt

end Color
end Gauge

/-! ## Reading on an angular arc -/

/-- Quiet through depth r. -/
def StillThrough (r : K) : Prop :=
  ∀ v y, |(j).level y| ≤ r → a.b.nom v y = (b).gCart y

/-- In this portion of a strip, read view coordinates with
relative width. -/
structure Scan (e : Bool) (X : ℝ) (v : K → View) : Prop where
  post : ∃ c, spindleGuard a 45 (v 0).x c
  price : ExactPrice X (v 0).x
  span {t} : t ∈ delta → (v t).Span j
  leg {t} : t ∈ delta → (v t).leg = Armor.leg a e
  quiet {t} : t ∈ delta → StillThrough a (1.1 * (v t).x)
  depth : Spark.Moves (X + 100 * due a) (fun t => (v t).x)
  path : Spark.Soft (100 * due a) (fun t => (v t).q)

namespace Scan
variable {a} {P : Paint} {dw X : ℝ} {v : K → View} {e : Bool}
variable (m : Scan a e X v) (h : Gauge a P dw)
include m h

theorem at_addr {t} (ht : t ∈ delta) : frame a e (addr a e (v t)) = v t :=
  h.frame_addr (m.span ht) (m.leg ht)

theorem label [ArcTheory] [GenericTheory] :
    Spark.Soft (64 * due a) (fun t => addr a e (v t)) := by
  obtain ⟨_, g⟩ := m.post
  have n := h.nonneg
  have z := h.addr_soft (m.span zero_mem_delta) (m.leg zero_mem_delta)
    (fun _ => m.span) (fun _ => m.leg) g m.price (by rarith [n]) m.path.1 m.depth m.path.2
  exact ⟨z.1, fun t ht => (z.2 t ht).mono (by rarith [n])⟩

theorem high {t} (ht : t ∈ delta) : height a (addr a e (v t)) = (v t).x :=
  congrArg View.x (m.at_addr h ht)

theorem slim [ArcTheory] [GenericTheory] :
    Slim a (40 * due a) 0 (fun t => addr a e (v t)) where
  labels := ⟨(m.label h).1, fun t ht => ((m.label h).2 t ht).mono (by rarith [h.nonneg])⟩
  ratio := by
    have f := m.high h zero_mem_delta
    constructor
    · simp_rw [f, div_eq_mul_inv]
      refine (m.path.1.apply 2 |>.mul (.const ((v 0).x)⁻¹)).congr fun t ht => ?_
      rw [m.high h ht]
    · intro t ht
      dsimp only
      rw [f, m.high h ht, ← sub_div, div_eq_mul_inv]
      exact ((m.depth t ht).mul_price m.price.low.inv).mono (by rarith [h.nonneg])
  pos := by rw [m.high h zero_mem_delta]; exact (h.duty m.post.choose_spec).1
  quiet t ht := by rw [m.high h ht]; exact m.quiet ht _

theorem paint [ArcTheory] [GenericTheory] (i) :
    Arc (fun t => P i (pair a (addr a e (v t)))) := by
  have z := m.label h
  have arc : Arc (fun t => height a (addr a e (v t))) :=
    (m.path.1.apply 2).congr fun _ ht => (m.high h ht).symm
  have ht : |(addr a e (v 0)).2| ≤ 4 := by
    have vs := m.span zero_mem_delta
    have vk := m.leg zero_mem_delta
    rw [h.addr_time vs vk]
    exact h.four vk vs.2.le
  apply h.stable m.post.choose_spec m.price ht i (arc.pair z.1.snd)
  intro t ht
  exact ⟨by
    dsimp
    rw [m.high h ht]
    exact (m.depth t ht).mono (by rarith [h.nonneg]), (z.2 t ht).snd⟩

end Scan

end GaugeSection

/-!
## Quiet islands on a glider

Here are the price tubes we'll use to test relative widths.
Radially we stay at high precision relative to a post on the depth
tape. In angle all the precision in this file just has to be good
on the Δ scale. In doing operations in a pocket chart, we may
recenter the Y pocket coordinate by a constant. We may need
quite different such constants on different test islands.
-/

local notation "w" => a.b.slip.dial
local notation "d" => due a
section Islands
local notation "D" => a.b.slip.dial.Δ

/-- Location of a wing arc, with a given clearance. -/
def arc (e : Bool) (r : K) : Set K :=
  Set.Icc ((b).a * (leg a e).lo b + (gap j - r * D))
    ((b).a * (leg a e).hi b - (gap j - r * D))

section
variable {a} {e : Bool} {r : K}

theorem arc_iff {v : View} (vk : v.leg = leg a e) :
    v.Y ∈ arc a e r ↔ gap j - r * D ≤ v.margin b := by
  rw [arc, View.margin, vk, le_min_iff, Set.mem_Icc]
  exact and_congr (by rw [add_comm, ← le_sub_iff_add_le]) (by rw [le_sub_comm])

theorem arc_move {Y Y' : K} {r' : K}
    (i : Y ∈ arc a e r) (h : High d (Y' - Y)) (hr : r + 0.1 ≤ r') :
    Y' ∈ arc a e r' := by
  have hp : Low d D := (ExactPrice.mon d).low
  have dp : 0 < D := mon_pos d
  have h' : High d (10 * (Y' - Y)) := by simpa using (Price.ofNat 10).mul_high h
  obtain ⟨l, u⟩ := abs_lt.mp ((h'.abs_lt hp).trans_eq (abs_of_pos dp))
  obtain ⟨i, k⟩ := i
  exact ⟨by karith [hr * dp, i, l], by karith [hr * dp, k, u]⟩

theorem arc_mono {Y r' : K} (i : Y ∈ arc a e r) (hr : r + 0.1 ≤ r') :
    Y ∈ arc a e r' :=
  arc_move i (by rw [sub_self]; exact .zero) hr

end

section Zone

/-- Gaps about angle Y, at clearance halfway between the
3 and 4 boundaries. -/
def lo (e : Bool) (Y : K) : K :=
  (b).a * (leg a e).lo b + (gap j - 3.5 * D) - Y

def hi (e : Bool) (Y : K) : K :=
  (b).a * (leg a e).hi b - (gap j - 3.5 * D) - Y

def zone (e : Bool) (Y : K) : Set K :=
  Set.Icc (lo a e Y) (hi a e Y)

namespace zone
variable {a} {e : Bool} {Y h h' Y' : K}

theorem iff_arc : h ∈ zone a e Y ↔ Y + h ∈ arc a e 3.5 := by
  rw [zone, lo, hi, arc, Set.mem_Icc, Set.mem_Icc, add_comm Y,
    sub_le_iff_le_add, le_sub_iff_add_le]

theorem zero (i : Y ∈ arc a e 3) : (0 : K) ∈ zone a e Y := by
  rw [iff_arc, add_zero]
  exact arc_mono i (by norm_num)

theorem inside (dY : High d (Y' - Y)) (hh : h ∈ zone a e Y) :
    Y' + h ∈ arc a e 4 :=
  arc_move (iff_arc.mp hh) (by simpa) (by norm_num)

theorem probe (dY : High d (Y' - Y)) (hh : h ∈ zone a e Y) (dh : High d (h' - h)) :
    Y' + h' ∈ arc a e 4 :=
  arc_move (iff_arc.mp hh) (by rw [add_sub_add_comm]; exact dY.add dh) (by norm_num)

theorem back (dY : High d (Y' - Y)) (hh : Y' + h ∈ arc a e 3) (dh : High d (h' - h)) :
    h' ∈ zone a e Y :=
  iff_arc.mpr (arc_move hh (by rw [add_sub_add_comm]; exact dY.sub_symm.add dh) (by norm_num))

end zone
end Zone

variable [Spindle]

/-- Through-water band. -/
structure Water (X : ℝ) (x : K) : Prop where
  pos : 0 < x
  price : ExactPrice X x
  small : x ≤ 2 * tip j
  quiet : StillThrough a (1.1 * x)
  post : ∃ c, spindleGuard a 45 x c

structure Peak (e : Bool) (X : ℝ) (x Y : K) : Prop where
  price : ExactPrice X x
  pos : 0 < x
  small : x ≤ tip j
  quiet : StillThrough a (2 * x)
  post : ∃ c, spindleGuard a 44 x c
  arc9 : Y ∈ arc a e 9

variable {a} {e : Bool} {X : ℝ} {x x' Y : K}

/-- In the water and on a wing arc, even at arbitrary Killing
coordinates, we have a good view lift. -/
theorem span_of (h : Water a X x) (hg : 10 * D < gap j)
    {v : View} (vk : v.leg = leg a e) (vx : v.x = x) (i : v.Y ∈ arc a e 10) :
    v.Span j :=
  ⟨by rw [vx, abs_of_pos h.pos]; exact h.small,
    (sub_pos.mpr hg).trans_le ((arc_iff vk).mp i)⟩

theorem Water.still (h : Water a X x) {l : Launch K} (hl : level b l = x) (v) :
    Still j (a.b.nom v) l :=
  ⟨_, by rw [hl, abs_of_pos h.pos]; karith [h.pos], h.quiet v⟩

variable [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] [PiecerAll] [Show]

namespace Peak
variable {P : Paint} {dw : ℝ} (u : Peak a e X x Y) (h : Gauge a P dw)
include u h

theorem stays (dx : High (X + 100 * d) (x' - x)) : Water a X x' := by
  have n := h.nonneg
  have q : High X (x' - x) := dx.mono (by rarith [n])
  have ten : High X (10 * (x' - x)) := by simpa using (Price.ofNat 10).mul_high q
  obtain ⟨l, r⟩ := abs_lt.mp ((ten.abs_lt u.price.low).trans_eq (abs_of_pos u.pos))
  obtain ⟨c, g⟩ := u.post
  exact {
    pos := by karith [l, u.pos]
    price := by simpa using u.price.add q
    small := by karith [r, u.small, u.pos]
    quiet := fun v y hy => u.quiet v y (hy.trans (by karith [r, u.pos]))
    post := ⟨_, h.stays g u.price (dx.mono (by rarith [n]))⟩
  }

theorem scan {v : K → View} {i : Bool}
    (vk : ∀ t ∈ delta, (v t).leg = leg a i)
    (vy : ∀ t ∈ delta, (v t).Y ∈ arc a i 10)
    (dx : ∀ t ∈ delta, High (X + 100 * d) ((v t).x - x))
    (dv : Spark.Soft (100 * d) (fun t => (v t).q)) :
    Scan a i X v where
  price := (u.stays h (dx 0 zero_mem_delta)).price
  post := (u.stays h (dx 0 zero_mem_delta)).post
  span ht := span_of (u.stays h (dx _ ht)) h.room (vk _ ht) rfl (vy _ ht)
  leg ht := vk _ ht
  quiet ht := (u.stays h (dx _ ht)).quiet
  depth t ht := (dx t ht).sub_trans (dx 0 zero_mem_delta).sub_symm
  path := dv

end Peak

end Islands

/-!
## Realizing glider sweeps and quiet readings

On visible footprints in quiet water, the observation is stationary.
This is true without choosing poses or lifts continuously. We give
the rule also in a changed sky; a reading can be copied over by a
simple offset (no motion in depth or angle). In particular it works
along an entire sweep segment.
-/

section ReefSection
open Silo.Passport Rotate

variable [Spindle] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] [PiecerAll] [Show]

def fee (a : Take) := Toll.base a.b.slip.year

/-- Quiet region background data after the viewing geometry and
painted pencils. -/
structure Reef (P : Paint) (dw : ℝ) : Prop extends Gauge a P dw where
  play : PlaysBack a
  paid : (a.costume (fee a)).Paid
  dress : (a.costume (fee a)).Dressed a.band
  clean : a.Clean
  role : a.role = .fly
  dialed : Dialed a
  studio : Studio j dw Cinema.camera
  reel (v) : ∃ r, Reel j dw r (a.b.nom v)
  lifts : Lifts (drum a).gain

namespace Reef
variable {a} {P : Paint} {dw : ℝ} (h : Reef a P dw)
variable {e : Bool} {i : K} {z : Coord K}
include h

theorem solo (e i) : Lens.Shot.Solo (cleared (a.gear (fee a))) (a.gear (fee a)) (a.half e i).shot :=
  (h.dress.calm i).shot e

theorem tau_ne : a.tau ≠ 0 := by
  rw [← h.clean.solo.tau false 0]
  exact ((h.solo false 0).meets 0).tau_pos.ne'

theorem projects (i) : Projects j (a.b.nom i) (Cinema.camera.move j (a.b.nom i)) :=
  h.studio.projects (h.reel i).choose_spec

theorem groom (e i) : Half.Groom (a.gear (Toll.base a.b.slip.year)) (a.half e i) :=
  ((h.clean.solo.fit.broad e).groom i)

theorem tiled (t) : (a.gear t).tiled = true := by
  change a.role.tiled = _
  rw [h.role]; rfl

theorem wind_level (s : Sky) (x) : (j).level ((wind s).pos x) = (j).level x := by
  change (b).x ((b).pitch _) = _
  rw [wind, Iso.pos_az_eq, h.reg.pitch_time, h.reg.pitch_rot]
  rfl

end Reef

/-- Visibility, decided entirely by paint at the footprint. -/
def Vis (P : Paint) (z : Coord K) : Prop :=
  (∃ t, 0 < P (.haze t) (pair a z)) ∨ 0 < P .flag (pair a z)

namespace Reef
variable {a} {P : Paint} {dw : ℝ} (h : Reef a P dw)
variable {e : Bool} {i : K} {z : Coord K}
include h

theorem vis_iff : Vis a P z ↔ (a.half e i).Visible z := by
  simp only [Half.Visible, (h.dyed e i).haze, (h.dyed e i).flag]
  rfl

theorem lit (l : 0 < (a.half e i).light z) : Vis a P z :=
  h.vis_iff.mpr (.inl ⟨false, ((h.groom e i).haze_light false l).symm ▸ one_pos⟩)

theorem flag (l : 0 < (a.half e i).flag z) : Vis a P z :=
  h.vis_iff.mpr (.inr l)

section
variable (v : Vis a P z)
include v

theorem vivid (e i) : 9 / 10 ≤ (a.half e i).ink z := by
  rw [(h.groom e i).check (.inl (h.vis_iff.mp v))]
  norm_num

theorem shows (e i) : (lamp (a.half e i)).Shows z :=
  .inr ((h.vis_iff.mp v).symm)

theorem framed (e) : Framed a e z :=
  h.ink e 0 (lt_of_lt_of_le (by norm_num) (h.vivid v e 0))

theorem engaged : ∃ c, Engaged a z c :=
  let ⟨_, c, s, _⟩ := h.framed v false
  ⟨c, s⟩

theorem envelope (e) : Viewer.Envelope j w a.crop (frame a e z) :=
  ((h.seen.lights e 0).shows (h.shows v e 0)).1

theorem pose (e i) :
    (a.half e i).win.pos z = observed j (a.b.nom i) (frame a e z) :=
  ((h.seen.lights e i).shows (h.shows v e i)).2.symm

theorem span (e) : (frame a e z).Span j :=
  h.spray.span (h.envelope v e).good

theorem bounds : 0.9 * (w).a ≤ height a z ∧ height a z ≤ tip j := by
  obtain ⟨l, r⟩ := h.spray.envelope (h.envelope v false)
  exact ⟨le_trans (by karith [h.depthBase]) l, r⟩

theorem high_pos : 0 < height a z :=
  lt_of_lt_of_le (mul_pos (by norm_num) h.depthBase) (h.bounds v).1

theorem frame_level (e) :
    (j).level ((frame a e z).cart b) = height a z :=
  h.studio.rules.level (h.span v e)

theorem stationary (e) (u : Still j (a.b.nom i) z.1) :
    (a.half e i).win.pos z = (frame a e z).cart b := by
  rw [h.pose v]
  obtain ⟨r, c, q⟩ := u
  exact (h.projects i).near (by rw [h.frame_level v]; exact c) q

theorem peak (e) {X : ℝ} (u : StillThrough a (2 * height a z))
    (p : ExactPrice X (height a z)) :
    Peak a e X (height a z) (frame a e z).Y :=
  let ⟨_, c, _, guard⟩ := h.framed v e
  ⟨p, h.high_pos v, (h.bounds v).2, u, ⟨c, guard⟩, (arc_iff rfl).mpr (h.envelope v e).margin⟩

end

/-- Even at level zero, a through-here quiet test
puts us in exact coordinates. -/
theorem fixed (i x)
    (u : ∀ y, |(j).level y| ≤ 1.1 * |(j).level x| → a.b.nom i y = (b).gCart y) :
    (viewer j (a.b.nom i)).map x = x := by
  rcases (abs_nonneg ((j).level x)).lt_or_eq with l | l
  · exact (h.projects i).near (by karith [l]) u
  · obtain ⟨r, p, c⟩ := (h.reel i).choose_spec.center
    exact (h.projects i).near (l.symm.trans_lt p) c

theorem return_height {x}
    (u : ∀ y, |(j).level y| ≤ 1.1 * |(j).level x| → a.b.nom i y = (b).gCart y)
    (v : Vis a P z) (p : (a.half e i).win.pos z = x) : height a z = (j).level x := by
  have c : (frame a e z).cart b = x :=
    (h.projects i).left.injective ((h.pose v e i).symm.trans (p.trans (h.fixed i x u).symm))
  rw [← c, h.frame_level v]

end Reef

abbrev wing (a : Take) (e : Bool) (i : K) := (a.stave i).wing e

abbrev atSea (a : Take) (e : Bool) (s : Sky) (z : Coord K) : K4 :=
  (wind s).symm.pos ((a.half e (s 2)).win.pos z)

namespace Reef
variable {a} {P : Paint} {dw : ℝ} (h : Reef a P dw)
variable {e : Bool} {s : Sky} {z : Coord K}
include h

theorem sea_height {x}
    (u : ∀ y, |(j).level y| ≤ 1.1 * |(j).level x| → a.b.nom (s 2) y = (b).gCart y)
    (v : Vis a P z) (p : atSea a e s z = x) :
    height a z = (j).level x := by
  have e₁ : (a.half e (s 2)).win.pos z = (wind s).pos x := by
    rw [← p, atSea, Iso.pos_pos_symm]
  rw [← h.wind_level s x]
  exact h.return_height (by simpa only [h.wind_level] using u) v e₁

end Reef

/-! ## Comparisons at matched depth and clock -/

def point (a : Take) (e : Bool) (x Y : K) := (x, time a e x Y)

/-- Label z at the footprint. No restriction on axial labels. -/
def Foot (a : Take) (e : Bool) (x Y : K) (z : Coord K) : Prop :=
  pair a z = point a e x Y

variable {a} {P : Paint} {dw : ℝ} {e : Bool} {z z' : Coord K} {x Y i : K}

section
omit [Spindle] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] [PiecerAll]
omit [Block] [Show] in
theorem Vis.copy (v : Vis a P z) (p : pair a z = pair a z') : Vis a P z' := by
  unfold Vis; rw [← p]; exact v

namespace Foot
theorem x_eq (p : Foot a e x Y z) : height a z = x := congrArg Prod.fst p

theorem t_eq (p : Foot a e x Y z) : z.2 = time a e x Y := congrArg Prod.snd p

theorem line {l : Launch K} (l₀ : level b l = x) (Y) :
    Foot a e x Y (l, time a e x Y) := Prod.ext l₀ rfl

theorem through (p : Foot a e x Y z) (Y') :
    Foot a e x Y' (z.1, time a e x Y') := line p.x_eq Y'

theorem pair_eq (p : Foot a e x Y z) (q : Foot a e x Y z') :
    pair a z = pair a z' := Eq.trans p (Eq.symm q)

end Foot
end

namespace Reef
variable (h : Reef a P dw)
include h

theorem foot (e z) : Foot a e (height a z) (frame a e z).Y z :=
  Prod.ext rfl h.elapsed.symm

theorem at_addr {v : View} (s : v.Span j) (k : v.leg = leg a e) :
    Foot a e v.x v.Y (addr a e v) := by
  exact Prod.ext (congrArg View.x (h.frame_addr s k)) (h.addr_time s k)

theorem y_eq (p : Foot a e x Y z) : (frame a e z).Y = Y := by
  change angle a e (height a z) z.2 = _
  rw [p.t_eq, p.x_eq]
  exact Drum.angle_time h.axis.ne' (h.nz _) _

theorem light_eq (p : Foot a e x Y z) (i) :
    (a.half e i).light z = P .light (point a e x Y) := by
  rw [(h.dyed e i).light, Function.comp_apply, show _ = _ from p]

theorem flag_eq (p : Foot a e x Y z) (i) :
    (a.half e i).flag z = P .flag (point a e x Y) := by
  rw [(h.dyed e i).flag, Function.comp_apply, show _ = _ from p]

/-! ## Launch width at a visible peak -/

theorem short (p : Foot a e x Y z) (l : 0 < (a.half e i).light z) :
    Y ∈ arc a e 3 := by
  have sh := (h.seen.lights e i).short l
  change -3 ≤ (frame a e z).clear _ _ at sh
  have pos : 0 < (w).Δ := mon_pos d
  have e₁ := (le_div_iff₀ pos).mp sh
  rw [← h.y_eq p]
  apply (arc_iff rfl).mpr
  karith [e₁, (h.spray.gap_room (frame a e z).x).1]

/-- Positive light forces the radial marker to persist on a whole arc. -/
theorem mark (l : 0 < (a.half e i).light z) :
    1 ≤ P.rad (height a z) :=
  ((h.groom e i).mark_light (h.tiled _) false l).symm.trans_le (h.radial e i false z)

theorem in_arc (p : Foot a e x Y z) (x₀ : 0 < P.rad x) (y : Y ∈ arc a e 4) :
    Vis a P z := by
  have g : Within a false (frame a e z) := (arc_iff rfl).mp ((h.y_eq p).symm ▸ y)
  have m : 0 < (a.half e 0).mark false z := by
    rw [h.within e 0 _ g]
    change 0 < P.rad (height a z)
    rwa [p.x_eq]
  exact h.flag (((h.groom e 0).flag_mark m).symm ▸ one_pos)

theorem hinge (i : Y ∈ arc a e 9) :
    |Y - (b).a * (leg a e).hinge| ≤ 2 * (b).a :=
  let v : View := ⟨leg a e, ![0, 0, 0, Y]⟩
  have ar : v.Y ∈ arc a e 10 := arc_mono i (by norm_num)
  h.spray.to_hinge ((sub_nonneg.mpr h.room.le).trans ((arc_iff rfl).mp ar))

variable [ArcTheory] {X : ℝ} {x' Y' : K}

theorem keeps_mark (pk : Peak a e X x Y) (m : 1 ≤ P.rad x)
    (dx : High (X + 100 * d) (x' - x)) : 0 < P.rad x' := by
  have δ : High 0 (P.rad x' - P.rad x) :=
    h.change (h.start pk.post.choose_spec) pk.price (by norm_num)
      (dx.mono (by rarith [h.nonneg])) (by rw [sub_self]; exact .zero) _
  have n := δ.abs_lt ExactPrice.one.low
  rw [abs_one] at n
  karith [m, (abs_lt.mp n).1]

theorem keeps_paint (pk : Peak a e X x Y)
    (dx : High (X + 100 * d) (x' - x)) (dy : High (100 * d) (Y' - Y)) (k) :
    High 0 (P k (point a e x' Y') - P k (point a e x Y)) := by
  have rg : |time a e x Y| ≤ 4 := h.time_bound (h.hinge pk.arc9)
  have g := h.start pk.post.choose_spec
  have τ := h.time_moves g pk.price (by rarith [h.nonneg]) rg dx dy
  exact h.change g pk.price rg (dx.mono (by rarith [h.nonneg]))
    (τ.mono (by rarith [h.nonneg])) _

end Reef

/-! ## Quiet copies -/

/-- Calm-side label to label of a sky. -/
def rig (s : Sky) (e : Bool) := offsetAt (s 0) (s 1) e

section
omit [Spindle] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] [PiecerAll] [Show]

theorem rig_pair (a : Take) (s : Sky) (e : Bool) (z : Coord K) :
    pair a (rig s e z) = pair a z := by
  have h : (rig s e z).1 2 = z.1 2 := by
    change _ + (_ : K) • (0 : K) = _
    rw [smul_zero, add_zero]
  rw [pair, level, h]; rfl

theorem rig_height (a : Take) (s : Sky) (e : Bool) (z : Coord K) :
    height a (rig s e z) = height a z :=
  congrArg Prod.fst (rig_pair a s e z)

omit [Request] [Design] [Forecast] in
theorem rig_onto (s : Sky) (e : Bool) : Function.Surjective (rig s e) :=
  fun z => ⟨(z.1 - offset (s 0) (s 1) e, z.2), Prod.ext (sub_add_cancel ..) rfl⟩
end

omit [Spindle] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] [PiecerAll] in
theorem Foot.rig (p : Foot a e x Y z) (s : Sky) :
    Foot a e x Y (Armor.rig s e z) := (rig_pair a s e z).trans p

namespace Reef
variable (h : Reef a P dw)
include h

theorem copy_to (s : Sky) (e) (v : Vis a P z)
    (u : Still j (a.b.nom i) z.1) (t : Still j (a.b.nom (s 2)) z.1) :
    Lens.Shot.Local (wind s).m (wind s).a
      (a.half e i).shot (a.half e (s 2)).shot z (rig s e z) :=
  h.play e i (s 2) (s 0) (s 1) z (h.vis_iff.mp v) u t

variable [Lens.Theory]

theorem aboard (s : Sky) (e) (v : Vis a P z)
    (t : Still j (a.b.nom (s 2)) z.1) :
    atSea a e s (rig s e z) = (frame a e z).cart b := by
  let r := h.solo e (s 2)
  have k : (a.half e (s 2)).win.pos (rig s e z) =
      (wind s).pos ((a.half e (s 2)).win.pos z) :=
    ((Lens.valid ..).alike r r (h.copy_to s e v t t)).pos
  rw [atSea, k, Iso.pos_symm_pos, h.stationary v e t]

/-- Recover calm view at any visible observation in quiet water. -/
theorem ashore {s : Sky} {x}
    (u : ∀ y, |(j).level y| ≤ 1.1 * |(j).level x| → a.b.nom (s 2) y = (b).gCart y)
    (v : Vis a P (rig s e z)) (p : atSea a e s (rig s e z) = x) :
    Vis a P z ∧ height a z = (j).level x ∧ (frame a e z).cart b = x := by
  have v' := v.copy (rig_pair ..)
  have l : height a z = (j).level x :=
    (rig_height ..).symm.trans (h.sea_height u v p)
  have t : Still j (a.b.nom (s 2)) z.1 :=
    ⟨_, by
      change |height a z| < _
      rw [← l, abs_of_pos (h.high_pos v')]
      karith [h.high_pos v'], u⟩
  exact ⟨v', l, (h.aboard s e v' t).symm.trans p⟩

omit [Lens.Theory] in
theorem still (v : Vis a P z) (u : StillThrough a (1.1 * height a z)) (i) :
    Still j (a.b.nom i) z.1 :=
  ⟨_, by
    change |height a z| < _
    rw [abs_of_pos (h.high_pos v)]
    karith [h.high_pos v], u i⟩

/-- Reading back from a quiet view in pose. -/
theorem back {V : View} {s : Sky} (vs : V.Span j)
    (vp : 0 < V.x) (u : StillThrough a (1.1 * V.x))
    (v : Vis a P z) (p : atSea a e s z = V.cart b) :
    Foot a e V.x V.Y z ∧ V.leg = leg a e := by
  obtain ⟨z, rfl⟩ := rig_onto s e z
  have u' : StillThrough a (1.1 * |(j).level (V.cart b)|) := by
    rw [h.studio.rules.level vs, abs_of_pos vp]
    exact u
  obtain ⟨v', _, eq⟩ := h.ashore (u' _) v p
  obtain ⟨k, x₀, y₀⟩ := h.studio.rules.uniq vs (h.span v' e) eq.symm
  rw [x₀, y₀]
  exact ⟨(h.foot e z).rig s, k⟩

end Reef

/-! ## Independence of the sweep signature -/

def signature (f : Wing K) (z : Coord K) :=
  (f.warp.slope z, f.warp.g (f.warp.bend z))

omit [Spindle] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] [PiecerAll] [Show]
  [Request] [Design] [Forecast] in
private theorem offset_onto (e : Bool) (dz : z.1 2 = z'.1 2) (t : z.2 = z'.2) :
    ∃ t s, offsetAt t s e z = z' := by
  let δ := (Wing.sign e : K)
  refine ⟨δ * (z'.1 1 - z.1 1), δ * (z'.1 0 - z.1 0), Prod.ext ?_ t⟩
  have c (a k : K) : a + δ * (δ * (k - a)) = k := by
    cases e <;> simp [δ, Wing.sign]
  funext i
  fin_cases i
  · exact c _ _
  · exact c _ _
  · change _ + δ * 0 = _
    rwa [mul_zero, add_zero]

namespace Reef
variable (h : Reef a P dw)
include h

theorem same [Lens.Theory] (p : Foot a e x Y z) (q : Foot a e x Y z')
    (u : StillThrough a (1.1 * x)) (v : Vis a P z) (i i') :
    signature (wing a e i) z = signature (wing a e i') z' := by
  have dz := p.x_eq.trans q.x_eq.symm
  have ex : -(z.1 2) = -(z'.1 2) := by
    change (b).x (-(z.1 2)) = (b).x (-(z'.1 2)) at dz
    simpa only [(b).atDepth_x h.axis.ne'] using congrArg (b).atDepth dz
  obtain ⟨t, s, rfl⟩ := offset_onto e (neg_inj.mp ex) (p.t_eq.trans q.t_eq.symm)
  have t₀ := h.still v (by rwa [p.x_eq])
  have L := h.play e i i' t s z (h.vis_iff.mp v) (t₀ i) (t₀ i')
  have A := (Lens.valid ..).alike (h.solo e i) (h.solo e i') L
  exact Prod.ext A.slope A.coord

theorem formulas (v : Vis a P z) (e i) :
    let f := (a.half e i).shot
    Lens.Formulas (a.gear (fee a)) f (wing a e i) (Lens.lens.mu f) z :=
  h.clean.formulas _ _ (h.vivid v e i)

theorem engine :
    ∃ r ∈ Set.Icc 0 d, ∀ e i, ∀ {z}, Vis a P z →
      let y := difZ (wing a e i).warp.slope z (0, 1)
      0 < y ∧ ExactPrice r y := by
  obtain ⟨r, l, n, t⟩ := h.dialed.torque
  refine ⟨r, ⟨l, n⟩, fun e i z v => ?_⟩
  obtain ⟨_, hz⟩ := h.engaged v
  have q := (h.dialed.clock e i hz).rate
  dsimp only
  rw [(h.formulas v e i).slope_deriv]
  have key := And.intro ((one_div_pos.mpr h.budget).trans_le q.1) (t e i hz)
  rw [← h.bare] at key
  exact key

end Reef

def stop (f : Wing K) (s : ChirpPair.Side) (z : Coord K) : K :=
  f.warp.limit s (f.warp.bend z)

def stopColor : ChirpPair.Side → Tint
  | .plus => .plus
  | .minus => .minus

namespace Reef
variable (h : Reef a P dw)
include h

theorem stop_eq (p : Foot a e x Y z) (v : Vis a P z) (i s) :
    stop (wing a e i) s z = P (stopColor s) (point a e x Y) := by
  change _ = _ at p
  rw [← p]
  cases s with
  | plus => exact (h.formulas v e i).plus.trans (congrFun (h.dyed e i).plus z)
  | minus => exact (h.formulas v e i).minus.trans (congrFun (h.dyed e i).minus z)

theorem brake_plus (v : Vis a P z) (p : 0 < stop (wing a e i) .plus z) :
    z.2 ≤ (w).Δ :=
  (h.seen.lights e i).plus (.inl (p.trans_eq (h.formulas v e i).plus))

theorem brake_minus (v : Vis a P z) (p : 0 < stop (wing a e i) .minus z) :
    -(w).Δ ≤ z.2 :=
  (h.seen.lights e i).minus (.inl (p.trans_eq (h.formulas v e i).minus))

end Reef

end ReefSection

/-! ## From a valid glider take -/

variable {a}

variable [Desk] [Calendar]

private theorem large (h : Capital a.b.slip) : 100 * (Calendar.dw * s 650) < d := by
  change _ < a.b.slip.dialPrices.Δ
  eprice [Calendar.dw_nonneg, h.η, h.Δ]

variable [T.Ridge] [Loop] [Cap]

private theorem sea {c₀ : ℝ} (st : Station j Calendar.dw c₀) (cash : Capital a.b.slip) :
    Sea a Calendar.dw := by
  obtain ⟨_, _, _, m, r, _, e, echo⟩ := st.data
  have n := m.weight
  have hd : 0 < (j).d := r ▸ m.pos 1
  have le : (j).d ≤ 1 :=
    r ▸ (m.anti zero_lt_one).le.trans_eq m.zero
  have pay : ExactPrice Calendar.dw (j).d := r ▸ (by simpa using m.exactPrice 1)
  have t := large cash
  have reg : (b).Regular d := echo.regular.mono (e.trans (by eprice [n, t]))
  refine {
    width := by eprice [n, t]
    price := (pay.pow _).inv.price.mono (by eprice [n, t])
    nonneg := by eprice [n, t]
    axis := reg.a.pos
    low := by simpa using reg.a.inv.inv (inv_ne_zero reg.a.pos.ne')
    reg := reg
    budget := inv_pos.mpr (pow_pos hd _)
    short_tip := pow_le_one₀ hd.le le
    room := ?_
    diam_pos := mul_pos (div_pos (Nat.cast_pos.mpr (c_pos (by decide))) (by norm_num)) (mon_pos _)
    depthBase := mon_pos _
    pay := (pay.pow _).inv.price.mono (by eprice [n, t])
  }
  have f := pay.pow (s 611)
  have p : Price d (10 * (w).Δ) := by simpa using! (Price.ofNat 10).mul (Price.mon d)
  exact lt_of_le_of_lt (le_abs_self _) (((p.high (by eprice [n, t])).abs_lt f.low).trans_eq
    (abs_of_pos (pow_pos hd _)))

variable [FlightTheory] [Spindle] [Cinema] [PiecerAll] [Show]
variable [Aperture] [Vista] [Bell] [Rider]
variable [Fit] [Shuttle] [Cash] [Lining] [Cellar] [Encore] [Ember] [Film] [Chock]
variable [AlmanacTables]

theorem reef {q : Province} (ok : q.OK) (valid : a.Valid q) (fly : a.role = .fly) :
    ∃ P, Reef a P Calendar.dw := by
  obtain ⟨i, r, event⟩ := valid.event
  let s : Stagebill := ⟨i, a.b, r⟩
  have hs : s.OK q := event
  have loaded : Loaded a s := by
    refine ⟨rfl, fly, ?_⟩
    have t := valid.plays
    rw [Take.plays, fly, Fit.eq, Show.colors] at t
    exact t
  have f := Cellar.screens ok
  have cash := Cash.audit ok hs
  have at₀ : a.At s (fee a) := ⟨valid.plays, rfl, cash.base _ _⟩
  have spun := Shuttle.pencils ok hs loaded
  obtain ⟨P, scene⟩ := Lining.scene ok
  have lit := scene.lit valid fly
  have u := event.hall.symm ▸ f.palace.camera
  have c := sea u cash.capital
  have studio := Cinema.plays u
  have reel (i) : ∃ r, Reel j Calendar.dw r (a.b.nom i) :=
    ⟨_, (f.film hs).reel i (le_max_left ..) (le_max_right ..)⟩
  exact ⟨P a, {
    toIlluminated := lit
    toSea := c
    cut := spun.cut
    circuit := studio.circuit (reel 0).choose_spec _
    spray := Chock.event ok event
    play := Encore.play ok valid fly
    paid := Ember.paid ok hs at₀.pays
    dress := Ember.dressed ok hs at₀.pays
    clean := Film.clean ok valid
    role := fly
    dialed := spun.dialed
    studio := studio
    reel := reel
    lifts := by rw [lit.gain]; exact ⟨_, spun.render.gain⟩
  }⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor
