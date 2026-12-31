module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Bobbin.Calibration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.ShuttleContract
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Weft.Pattern.Paid
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Workshop for bare glider pencils

Manufacturing pencils around the calibration engine. We specify them
both at real inputs and in the zoom, prove analytic estimates, and
track agreement of the two versions for modeling.

* `spindle`: the builder
* `Panel`: ingredients for doing estimates. Here we have sufficient
  funding to resolve the strips and quantize the phase data
* `Panel.Active`: where we're using a ray. Strip calibration there is
  literal on neighborhoods, giving the precise geometry for
  `Calibration`
* `Panel.Spin`: motion through a quiet strip. Analyticity for these
  concerns some of our **sharpest** estimates. It need not be borne by
  broad uniform analytic bounds alone (which can be expensive, e.g.
  when we have very thin strips): we can work very locally on the strip
  with relative depth accuracy, and get a `Scene.Drive`.

This is the A layer of ADS rgeo; cf. rattach and roptic for sharpness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Bobbin

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option genSizeOf false
set_option genInjectivity false

section
open scoped KSolve
open Ultra Set ZoomCalc DSL Geod
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise T.Glide.Swift

/-!
## Building a spindle

Bare geodesic pencils for both real and zoomed use. Formulae literal in the inputs
except for rendered choices (basically rounding) which stay invariant across snapshots.
-/

section

variable [Request] [Design] [Block]

open T.Glide

/-- Stamp for a color. Use the same stamp across both wings and all snapshots. -/
structure Rig (A : Type) where
  h : Hall A
  j : Year.Color
  crop : Crop
  p : Table A
  w : Wheel A
  τ : A
  thread : Weft.Pattern A

section
variable {A : Type} [Field A]

/-- Soft clip fixing `[-2v, 2v]`, bounded by `3v`. -/
def bend (step : A → A) (v x : A) :=
  x * (step (3 + x / v) * step (3 - x / v))

/-- The window follows the actual trajectory wherever we use the ray.
For global estimates we clip into a slightly bigger working region. -/
def clip (h : Hall A) (step : A → A) (z : Coord A) : Coord A :=
  let l := z.1
  let x := bend step (h.d ^ s 612) (level h.ann l)
  (![l 0, l 1, -h.ann.atDepth x], bend step 1 z.2)

/-- Knit in stationary coordinates with the evident period lattice. -/
def knitting (π mesh : A) : Weft.Knitting A :=
  ⟨(2 * π)⁻¹ • 1, 0, mesh⟩
end

namespace Rig
section
variable {A : Type} (r : Rig A)
abbrev m := model r.j
abbrev shade := Fly.shade r.j
abbrev ink := r.w.ink r.j
abbrev tape := r.w.tape r.crop

variable [Field A]

def knob : Knobs A :=
  let D := r.p.chirp r.m
  let Q := r.h.d ^ s 607
  let P := r.h.d ^ s 606
  ⟨r.h.d ^ s 611, Chirp.q D Q, Chirp.p D Q P, r.thread.matrix⟩

abbrev rise := level r.h.ann
abbrev ω := slope r.h.ann

variable [LinearOrder A]

def gain := r.w.gain r.h.ann r.p r.crop r.j
def fringe := r.w.fringe r.h.ann r.crop r.j
abbrev tilt := r.w.tilt r.h.ann r.crop r.j
def guide (e : Bool) (g : Background A) := r.p.guide r.h.ann g e r.gain

def blank (e : Bool) (g : Background A) (pos : Coord A → Vec4 A) : Blank A where
  win := ⟨pos, 0, 0, r.τ⟩
  guide := r.guide e g
  fringe := r.fringe
  tau := r.τ
  port := r.knob.port
  ink := 0
  light := fun _ => 1
  shine := 0
  canvas := 0
  hinge := 0
  plus := 0
  minus := 0
  flag := 0
  knit := r.thread.knit
  fine := 0
  q := fun _ => r.knob.q
  p := fun _ => r.knob.p
  mark := 0
  haze := 0

end

def raw (r : Rig ℝ) (e : Bool) (g : Background ℝ) : Half ℝ :=
  (r.blank e g (Geod.Raw.Z r.τ (r.guide e g) ∘ clip r.h Real.smoothTransition)).flyRaw

variable [Zoom] (r : Rig K)

def trim := clip r.h K.smoothTransition
def window (e : Bool) (g : Background K) := (r.guide e g).Z ∘ r.trim

def bare (e : Bool) (g : Background K) : Half K :=
  (r.blank e g (r.window e g)).fly

end Rig

variable [Forecast]
abbrev cell := Role.fly.cell

section
variable (x : Print) (j : Year.Color)
abbrev wavelength := x.year.leaflet.tau (cell j)
abbrev cords := knitting Real.pi (x.year.leaflet.mesh (cell j))

def cutoffRaw (h : Hall ℝ) (d : D.Dial ℝ) (k : Crop) :=
  let lim := match k with
    | .full => 0
    | .lite => 1e-11 * d.W
    | .lower => (h.d ^ s 630) / 10
  max (0.9965 * d.a) lim

variable [T.Ridge] [Loop] [Cap] [FlightTheory]
def tableRaw := FlightTheory.printer.raw (wavelength x j) x.hall (model j)
def wheelRaw :=
  let d := x.year.dial
  Wheel.raw (d.Δ ^ 6) (cutoffRaw x.hall d)
    (x.hall.d ^ s 612 - 46.5 * d.Δ) (d.Δ ^ 4)
    (fun j => wavelength x j / (2 * Real.pi))
    (fun j => (x.year.leaflet.ratio (cell j) * (2 * Real.pi))⁻¹)
    (fun j => (tableRaw x j).axial 0) (slope x.hall.ann)
end

section
local instance [Zoom] : Zero (D.Dial K) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

def readDial [Zoom] (x : Hy (D.Dial ℝ)) : D.Dial K := readExt x

omit [Request] [Design] [Forecast] [Block] in
theorem readDial_eq [Zoom] {x : Hy (D.Dial ℝ)} {d : D.Dial K} (h : Reads d x) :
    readDial x = d :=
  readExt_eq h
end

variable [T.Ridge] [Loop] [Cap] [FlightTheory]

def realRig (x : Print) (k : Crop) (j : Year.Color) : Rig ℝ :=
  ⟨x.hall, j, k, tableRaw x j, wheelRaw x, wavelength x j, (cords x j).weft⟩

def zoomWheel [Zoom] (x : Hy Print) :=
  Wheel.read (shadowCard x).hall (readDial x.year.dial) (wheelRaw x)

def zoomRig [Zoom] (x : Hy Print) (k : Crop) (j : Year.Color) : Rig K :=
  let a := shadowCard x
  ⟨a.hall, j, k, Table.of a.hall (model j), zoomWheel x,
    a.year.leaflet.tau (cell j), Weft.woven (cords x j)⟩

/-- Spindle for building glider pencils. -/
@[instance_reducible] def spindle : Spindle where
  wheelRaw x := wheelRaw x
  gainRaw x k j := (realRig x k j).gain
  bareRaw x g k j e := (realRig x k j).raw e g.nom
  wheel := zoomWheel
  speed x k j := (zoomRig x k j).gain
  knob x j := (zoomRig x .full j).knob
  bare x g k j e := (zoomRig x k j).bare e g.nom

end

/-!
## Panel budget

Abstract allowances and working conditions for one setup.
Fees here can be paid by the `Roomy` schedule.
-/

section
open T.Glide Filter
open ZoomCalc.Cart (size)
variable [Request] [Design] [Block] [Zoom]

open Stave

/-- One operating setup: the stamp, its stationary geometry,
the nominations across snapshots, depth/aperture units
and fee schedule. -/
structure Panel extends Rig K where
  dw : ℝ
  base : Ground h dw
  op : Operates h dw (model j) p
  g : K → Background K
  dial : D.Dial K
  δ : ℝ
  G : Gear

namespace Panel
variable (a : Panel)

def scene (e : Bool) : Scene :=
  ⟨a.h, a.dw, a.base, a.m, a.p, e, a.op⟩

abbrev B := bid a.G
abbrev A := ask a.G
abbrev reserve := a.B / 10 ^ 14
abbrev Δ := a.dial.Δ
abbrev μ := a.Δ ^ 4
abbrev σ (c : K) := c * a.μ
abbrev cut := Wheel.cutoff a.h a.dial
abbrev step := Wheel.tileStep a.τ
abbrev snap := Wheel.baseStep a.G.ratio
abbrev half (e : Bool) (v : K) := a.bare e (a.g v)
abbrev cost := overhead a.dw

/-- Basic financing.

* `cost` (a generous coarse fee) ≪ δ ≪ bid.
* We can pay for crop depth cutoff and aperture even with
  bid / 10^14.
* Quantization is much finer than bid. -/
structure Funded : Prop where
  δ : 10000 * a.cost < a.δ
  bid : 100 * a.δ ≤ a.reserve
  aperture : ExactPrice a.δ a.Δ
  pos : 0 < a.Δ
  low : Low a.reserve (a.cut a.crop)
  cuts (k) : 0 < a.cut k
  tile : a.G.tiled = true
  pitch : 10 ^ 20 * a.B ≤ a.G.pitch
  τ : ExactPrice a.G.pitch a.τ
  τ_pos : 0 < a.τ
  ratio : 0 < a.G.ratio
  fine : Price a.B a.G.ratio⁻¹
  port : a.G.port = a.knob.port
  cost : a.cost ≤ a.G.cost
  offset : a.cost ≤ a.G.offset
  eta : a.cost ≤ a.G.η

/-- Funded and ready for the trajectory estimates. -/
structure On : Prop extends a.Funded where
  pitch_zero : |a.h.ann.p₀| ≤ a.h.d⁻¹
  air (v) : Air a.h a.B (a.g v)
  joint : UniformZ a.B (Function.uncurry a.g)
  drift (v v' x) : Price 0 (a.g v x - a.g v' x)
  shelves : a.w.Shelves a.h a.dial
  quantized : a.ink.Quantized a.tape a.shade a.step a.snap a.μ (a.p.axial 0) a.ω

theorem ask_bid : a.A = 10 ^ 17 * a.B := by unfold A B ask bid; ring

theorem cost_nn : 0 ≤ a.cost := by price [a.base.weight]

variable {a}

namespace Funded
variable (u : a.Funded)
include u

theorem depth : 0 < a.δ := by price [u.δ, a.cost_nn]

theorem reserve : 0 < a.reserve := by price [u.bid, u.depth]

theorem bid_pos : 0 < a.B := by price [u.reserve]

theorem ask : 0 ≤ a.A := by price [a.ask_bid, u.bid_pos]

theorem room : 100 * a.cost ≤ a.B := by price [u.bid, u.δ, u.depth]

theorem tiny : a.Δ < a.h.d ^ s 620 :=
  lt_of_abs_lt <| by
    have k := (u.aperture.price.high (show a.cost < a.δ by price [u.δ, u.depth])).abs_lt
      (a.base.at_power _).low
    rwa [abs_of_pos (pow_pos a.base.dial.1 _)] at k

theorem half : a.Δ ≤ 1 / 100 := by ksolve (dial := a.base.dial) [u.tiny]

theorem mesh_pos : 0 < a.Δ ^ 6 := pow_pos u.pos _
theorem mesh_tiny : 100 * a.Δ ^ 6 < 1 :=
  by ksolve [pow_le_pow_left₀ u.pos.le u.half 6]

theorem slip : ExactPrice (4 * a.δ) a.μ := by
  simpa only [Nat.cast_ofNat] using u.aperture.pow 4

theorem radius : ExactPrice (6 * a.δ) (a.Δ ^ 6) := by
  simpa only [Nat.cast_ofNat] using u.aperture.pow 6

end Funded

omit [Request] [Design] [Block] in
theorem taupe : ExactPrice 0 (2 * K.pi) := by
  unfold K.pi
  zprice [Real.pi_pos]

omit [Request] [Design] [Block] in
theorem taupe_pos : 0 < 2 * K.pi := by ksolve [K.pi_pos]

namespace Funded
variable (u : a.Funded)
include u

theorem step_pos : 0 < a.step := div_pos u.τ_pos taupe_pos

theorem step : Price a.B a.step := by
  unfold Panel.step Wheel.tileStep
  zprice [u.pitch, u.bid_pos, u.τ, taupe]

theorem snap_pos : 0 < a.snap := inv_pos.mpr (mul_pos u.ratio taupe_pos)

theorem snap : Price a.B a.snap := by
  rw [Panel.snap, Wheel.baseStep, mul_inv]
  zprice [u.fine, taupe]

theorem small : a.step < a.h.d ^ s 620 := by
  have h : Low a.cost (a.h.d ^ s 620) := (a.base.at_power _).low
  have k := (u.step.high (show a.cost < a.B by price [u.room, u.bid_pos])).abs_lt h
  ksolve (dial := a.base.dial) [k]

theorem snapped {x} (hx : Price a.B x) : x ≤ a.μ * (a.cut a.crop) / 20000 := by
  have h := u.slip.low.mul u.low
  have hx' : Price a.B (20000 * x) := by zprice [hx]
  have k := (hx'.high (show _ < a.B from ?_)).abs_lt h
  · ksolve [k, pow_pos u.pos 4, u.cuts a.crop]
  · price [u.bid, u.reserve]

end Funded

variable (a)

abbrev guard := a.tape.Guard 45 a.shade
abbrev speed (z : Coord K) := a.gain (a.rise z.1)

structure Active (c : K) (z : Coord K) : Prop where
  guard : a.guard (a.rise z.1) c
  lap : |a.speed z * z.2| ≤ range a.h a.m

theorem axial (x) : Between (toll a.h) (-a.p.axial x) :=
  a.op.clipped.axial x

theorem axial_ne (x) : a.p.axial x ≠ 0 :=
  (neg_pos.mp (a.base.paid_pos (a.axial x))).ne

/-- Common valuation of launch frequencies. -/
theorem axial_price : ∃ m, ∀ x, ExactPrice m (a.p.axial x) := by
  obtain ⟨m, h⟩ := exists_exact (a.axial_ne 0)
  refine ⟨m, fun x => ?_⟩
  suffices k : ExactPrice 0 (a.p.axial x / a.p.axial 0) by
    simpa only [zero_add, div_mul_cancel₀ _ (a.axial_ne 0)] using k.mul h
  have k := a.op.clipped.stable x
  have v : Low 0 (1 / 2 : K) := by zprice []
  exact ⟨(Price.ofNat 2).of_abs_le (by change |_| ≤ |(2 : K)|; ksolve [k, a.axial_ne 0]),
    v.of_abs_le (by ksolve [k, a.axial_ne 0])⟩

namespace On
variable {a} (u : a.On)
include u

theorem good : a.tape.Good := u.shelves.good _

theorem tape_low : a.tape.low = a.cut a.crop := u.shelves.low _

theorem width : a.tape.width = a.Δ ^ 6 := u.shelves.width _

theorem ink_error : |a.ink.axial / a.p.axial 0 - 1| ≤ 0.001 := by
  have h := (a.axial 0).1
  unfold toll at h
  rw [div_sub_one (a.axial_ne 0)]
  ksolve (dial := a.base.dial) [h, u.quantized.axial.close, u.small]

theorem ink : |a.ink.axial| ≤ (a.h.d ^ s 603.1)⁻¹ := by
  have h := a.axial 0
  unfold Between toll at h
  ksolve (dial := a.base.dial) [h, u.quantized.axial.close, u.small]

/-- Change in slope across a strip is very small. -/
theorem drift_slope {x c} (h : a.tape.Guard 50 a.shade x c) :
    |(a.ω x - a.ω c) * a.ink.axial| ≤ a.μ * c / 20000 := by
  let b := a.h.ann
  have e : a.ω x - a.ω c = (x - c) / b.a * b.vz / b.ut := by
    simp only [Rig.ω, slope, Ann.atDepth, b]; ring
  rw [e]
  have k := h.2.2
  rw [u.width] at k
  unfold b
  have pc := u.good.post_pos h.1
  obtain ⟨m, pm⟩ := exists_exact pc.ne'
  have p : Price (6 * a.δ + m) (50 * a.Δ ^ 6 * c) := by zprice [u.aperture, pm]
  have q := p.of_abs_le (k.le.trans (le_abs_self _))
  have i := (a.base.at_power _).inv.price.of_abs_le (u.ink.trans (le_abs_self _))
  have r : Low (4 * a.δ + m) (a.μ * c / 20000) := by zprice [u.aperture, pm]
  rw [← abs_of_pos (div_pos (mul_pos (pow_pos u.pos 4) pc) (by ksolve [] : (0 : K) < 20000))]
  refine (High.abs_lt ?_ r).le
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have g := a.base.regular
  zprice [q, i, g.a.inv, g.ut.inv, g.vz.val, u.δ, a.base.weight]

theorem phase : a.ink.Ready a.tape a.shade a.μ a.ω := by
  apply u.quantized.ready u.good (pow_pos u.pos _) _ _ u.drift_slope
  · rw [u.tape_low]
    exact u.snapped u.step
  · rw [u.tape_low]
    exact (u.snapped u.snap).trans (by ksolve [u.snap_pos, u.snapped u.snap])

theorem small_angle (x) : |a.tilt x - 1| ≤ 1 / 1000 :=
  u.phase.tilt_close x

theorem periods {c} (h : a.tape.post a.shade c) (k : a.tape.duty a.shade c) :
    a.w.Periodic a.j c a.τ a.G.ratio :=
  Wheel.periodic u.quantized h k

theorem gain (x) : a.gain x ∈ Icc 0.99 1.01 :=
  Wheel.gain_mem u.phase x (a.axial_ne 0) (a.op.clipped.stable x) u.ink_error

end On

end Panel

/-!
## Analytic fabric

The gain and tilt can be kept analytic by a coarse width or,
on an active strip, by high relative depth accuracy at aperture cost.
-/

namespace Panel

variable (a : Panel)

theorem rise_hol (s) : Hol a.rise s :=
  .mul (.const _) ((Hol.id.apply 2).neg.sub (.const _))

theorem rise_disc (p : ℝ) (l) : MapsTo a.rise (disc p l) (disc p (a.rise l)) :=
  fun _ => a.base.level_high

abbrev tick := a.ink.tick a.tape a.shade
abbrev lag := a.ink.lag a.tape a.shade

def fabric (x : K) :=
  (a.gain x, a.tilt x, a.tick x, a.lag x)

abbrev postage := 100 * a.reserve

open Strip

namespace On
variable {a} (u : a.On)
include u

theorem fine_width {x y} (h : High a.postage (y - x)) : a.tape.Fine x y :=
  u.good.fine_abs h <| by
    rw [u.width, u.tape_low]
    exact (u.radius.low.mul u.low).mono (by price [u.bid, u.reserve])

theorem center {x c} (h : a.guard x c) :
    a.cut a.crop ≤ c ∧ c ≤ tip a.h := by
  obtain ⟨lo, hi⟩ := u.good.bound h.1 h.2.1
  rw [u.tape_low] at lo
  rw [u.shelves.high, Wheel.endcut] at hi
  exact ⟨lo, hi.trans (by ksolve [u.pos])⟩

theorem tight {x c} (h : a.guard x c) :
    0 < c ∧ |x - c| ≤ c / 4 := by
  have k := h.2.2
  rw [u.width] at k
  have p := u.good.post_pos h.1
  have b : 45 * a.Δ ^ 6 ≤ 1 / 4 :=
    by ksolve [pow_le_pow_left₀ u.pos.le u.half 6]
  exact ⟨p, by ksolve [k, mul_le_mul_of_nonneg_right b p.le]⟩

theorem center_price {x c} (h : a.guard x c) :
    Price 0 c ∧ Low a.reserve c :=
  ⟨(a.base.tip_price.price.of_le (u.tight h).1.le (u.center h).2).mono
    (by price [a.base.weight]), u.low.of_abs_le (by ksolve [u.cuts a.crop, (u.center h).1])⟩

theorem frac {x c p} (h : a.guard x c) (hp : Low p c) : Low p (x / 2) := by
  have k : Low p (c / 4) := by zprice [hp]
  exact k.of_abs_le (by ksolve [u.tight h])

variable [ArcTheory] [ElemTheory]

theorem fabric {x p} (hf : fare a.dw ≤ p)
    (h : ∀ {y z}, High p (y - x) → High p (z - y) → a.tape.Fine y z) :
    Hol a.fabric (disc p x) := by
  intro Y hy hd
  have ay : Arc (fun t => a.p.axial (Y t)) :=
    ((a.op.clipped.shifts.hol x).arc hy (hd.mono_right (disc_anti hf))).snd.snd
  have slope : Arc (fun t => a.ω (Y t)) := by
    simp only [Rig.ω, Fly.slope, Ann.atDepth, div_eq_mul_inv]
    exact .mul (.add (.const _) (.mul (.add (.const _) (hy.mul (.const _))) (.const _))) (.const _)
  have ray : a.tape.Ray Y :=
    ⟨u.good, u.shelves.step _, hy,
      fun _ ht _ hs => h (hd ht) (High.sub_trans (hd hs) (High.sub_symm (hd ht)))⟩
  have tilt := u.phase.arc ray slope
  obtain ⟨m, g⟩ := a.axial_price
  exact ((tilt.mul (.const _)).div ay (fun _ _ => (g _).price) (g _).low).pair
    (tilt.pair ((ray.tick _ _).pair (ray.lag _ _)))

theorem fabric_postage (x) : Hol a.fabric (disc a.postage x) :=
  u.fabric (by unfold fare; price [u.bid, u.δ, a.base.weight]) (fun _ => u.fine_width)

theorem fabric_sharp {x c p} (h : a.guard x c) (hp : Low p c) :
    Hol a.fabric (disc (p + 16 * a.δ) x) := by
  have p0 : 0 ≤ p := le_of_not_gt fun k => hp ((u.center_price h).1.high k)
  apply u.fabric (by unfold fare; price [p0, u.δ, a.base.weight])
  intro y z hy hz
  have k := u.frac h hp
  have v : Low p (max y a.tape.low) :=
    k.of_abs_le (by ksolve [(hy.mono (by price [u.depth])).abs_lt k, u.tight h])
  apply u.good.fine hz
  rw [u.width]
  exact (u.radius.low.mul v).mono (by price [u.depth])

omit [ArcTheory] [ElemTheory] in
theorem gain_price (x) : Price 0 (a.gain x) :=
  (Price.ofNat 2).of_abs_le (by
    change |_| ≤ |(2 : K)|
    ksolve [(u.gain x).1, (u.gain x).2])

theorem strength (l) : FairZ (a.B / 10) l (a.gain ∘ a.rise) :=
  ⟨by price [u.bid_pos],
   (((u.fabric_postage _).fst).comp (a.rise_hol _) (a.rise_disc _ l)).mono
      (disc_anti (by price [u.bid_pos])),
   fun _ _ => (u.gain_price _).mono (by price [u.bid_pos])⟩
end On

def roll (v : K) (z : Coord K) : Roll :=
  ⟨a.g v, a.gain, a.fringe, a.B, z⟩

/-- In trimmed range for global estimates. -/
structure Works (z : Coord K) : Prop where
  height : |a.rise z.1| ≤ 3 * tip a.h
  time : |z.2| ≤ 3

theorem range : Fly.range a.h a.m ≤ 1.8 := by
  unfold Fly.range; split
  · ksolve [a.base.regular.offR.2]
  · ksolve [a.base.regular.offL.2]
  · have h : K.pi < 3.15 := by
      have h := K.real_strictMono Real.pi_lt_d2
      norm_num only [map_div₀, map_ofNat] at h ⊢
      exact h
    ksolve [h]

variable {a}

namespace On
variable (u : a.On) {z : Coord K} {c : K}
include u

theorem early (k : a.Active c z) :
    |a.rise z.1| < 2 * tip a.h ∧ |z.2| < 2 := by
  constructor
  · ksolve [u.tight k.guard, (u.center k.guard).2]
  · ksolve [k.lap.trans a.range, (u.gain (a.rise z.1)).1]

theorem works (k : a.Active c z) : a.Works z :=
  ⟨by ksolve [(u.early k).1], by ksolve [(u.early k).2]⟩

variable [ArcTheory] [ElemTheory]

theorem setUp (k : a.Works z) (e v) : (a.scene e).SetUp (a.roll v z) := by
  have h : |a.rise z.1| < 5 * tip a.h := by ksolve [k.height, a.base.tip_pos]
  have t : |z.2| < 10 := by ksolve [k.time]
  have t' : |a.speed z * z.2| < 10 := by
    ksolve [k.time, (u.gain (a.rise z.1)).1, (u.gain (a.rise z.1)).2]
  have f : 100 * fare a.dw ≤ a.B := by unfold fare; price [u.room, a.base.weight]
  have g := u.gain (a.rise z.1)
  have g₁ : a.speed z ∈ Icc 0.9 1.1 := ⟨by ksolve [g.1], by ksolve [g.2]⟩
  have g₂ : a.speed z ∈ Icc 0.95 1.05 := ⟨by ksolve [g.1], by ksolve [g.2]⟩
  exact ⟨⟨f, h.le, t.le, u.air v, u.strength _, g₁⟩, ⟨h, t⟩, ⟨h, t'⟩, g₂⟩

theorem ready (k : a.Works z) (e v) :
    (a.guide e (a.g v)).Ready a.B (scale a.h) z :=
  (u.setUp k e v).shoots.ready

end On

end Panel
end

/-!
## Window clip

Bend into the working rectangle, fixing an open neighborhood of active labels
and keeping width.
-/

section

open T.Glide Filter
open ZoomCalc.Cart (size)
variable [Zoom]

variable {v x : K} {p : ℝ}

theorem bend_eq (h : |x| ≤ 2 * v) (hv : 0 < v) :
    bend K.smoothTransition v x = x := by
  rw [bend, K.smoothTransition.one_of_one_le (by ksolve [h, hv]),
    K.smoothTransition.one_of_one_le (by ksolve [h, hv]), one_mul, mul_one]

theorem bend_le (hv : 0 < v) :
    |bend K.smoothTransition v x| ≤ 3 * v := by
  by_cases r : x ≤ -3 * v
  · rw [bend, K.smoothTransition.zero_of_nonpos (by ksolve [r, hv])]
    ksolve [hv]
  by_cases l : 3 * v ≤ x
  · have k : 3 - x / v ≤ 0 := by ksolve [l, hv]
    rw [bend, K.smoothTransition.zero_of_nonpos k]
    ksolve [hv]
  have b (x : K) : |x.smoothTransition| ≤ 1 :=
    (abs_of_nonneg (K.smoothTransition.nonneg x)).trans_le (K.smoothTransition.le_one x)
  rw [bend, abs_mul, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg x) ?_).trans (by ksolve [r, l])
  exact (mul_le_of_le_one_left (abs_nonneg _) (b _)).trans (b _)

theorem bend_fair [ElemTheory] (hv : 0 < v) (hp : 0 ≤ p) (h : ExactPrice p v) (x : K) :
    FairZ p x (bend K.smoothTransition v) := by
  have d : Hol (· / v) (disc p x) := by
    simp only [div_eq_mul_inv]; exact .mul .id (.const _)
  have k {y} (hy : y ∈ disc p x) : High 0 (y / v - x / v) := by
    rw [← sub_div]; exact ((mem_disc.mp hy).div h.low).mono (by price [])
  refine ⟨hp, Hol.id.mul (((hol_smoothTransition (3 + x / v)).comp ((Hol.const 3).add d) ?_).mul
    ((hol_smoothTransition (3 - x / v)).comp ((Hol.const 3).sub d) ?_)), ?_⟩
  · intro y hy; rw [mem_disc, add_sub_add_left_eq_sub]; exact k hy
  · intro y hy; rw [mem_disc, sub_sub_sub_cancel_left]; exact (k hy).sub_symm
  intro y _
  have q : Price (-p) (3 * v) := by zprice [h, hp]
  exact q.of_abs_le ((bend_le hv).trans (le_abs_self _))

variable [Request] [Design] [Block]
namespace Panel

variable (a : Panel)

theorem trim_works (z) : a.Works (a.trim z) := by
  refine ⟨?_, (bend_le zero_lt_one).trans (by ksolve [])⟩
  change |a.h.ann.x (- -a.h.ann.atDepth _)| ≤ _
  rw [neg_neg, a.h.ann.x_atDepth a.base.regular.a.pos.ne']
  exact bend_le a.base.tip_pos

variable {a}

theorem trim_eq {z} (hx : |a.rise z.1| ≤ 2 * tip a.h) (ht : |z.2| ≤ 2) :
    a.trim z = z := by
  have h := congrArg a.h.ann.atDepth (bend_eq hx a.base.tip_pos)
  have e := h.trans (a.h.ann.atDepth_x a.base.regular.a.pos.ne' _)
  refine Prod.ext ?_ (bend_eq (by ksolve [ht]) zero_lt_one)
  ext i
  fin_cases i
  · rfl
  · rfl
  · exact (congrArg Neg.neg e).trans (neg_neg _)

theorem On.window (u : a.On) {z c} (k : a.Active c z) (e v) :
    (a.half e v).win.pos =ᶠ[nhdsZ z] (a.guide e (a.g v)).Z := by
  obtain ⟨hx, ht⟩ := u.early k
  obtain ⟨p, d⟩ := exists_low (sub_pos.mpr ht).ne'
  filter_upwards [disc_mem_nhdsZ p, Scene.rise_lt (c := a.scene e) hx] with y hy g
  change (a.guide e (a.g v)).Z (a.trim y) = _
  have i : High p (y.2 - z.2) := (mem_disc.mp hy).snd
  rw [trim_eq g.le (by ksolve [ht, i.abs_lt d])]

namespace On
variable [ElemTheory] (u : a.On)
include u

theorem trim_hol (z) : Hol a.trim (disc a.A z) := by
  intro y hy hd
  have x := (a.rise_hol univ).arc hy.fst (mapsTo_univ ..)
  have h := (bend_fair a.base.tip_pos (by price [a.base.weight])
    a.base.tip_price (a.rise z.1)).hol.arc x (fun t ht =>
      disc_anti (by price [u.room, a.base.weight, a.ask_bid])
        (a.rise_disc _ _ (mem_disc.mp (hd ht)).fst))
  have h₂ := (bend_fair zero_lt_one le_rfl ExactPrice.one z.2).hol.arc hy.snd (fun t ht =>
    disc_anti u.ask (mem_disc.mp (hd ht)).snd)
  refine ⟨?_, h₂⟩
  intro i; fin_cases i
  · exact hy.fst.apply 0
  · exact hy.fst.apply 1
  · change Arc (fun t => -a.h.ann.atDepth _)
    simp only [Ann.atDepth, div_eq_mul_inv]
    exact .neg (.add (.const _) (h.mul (.const _)))

theorem trim_disc [ArcTheory] (z) :
    MapsTo a.trim (disc a.A z) (disc (Geod.fee a.B) (a.trim z)) := by
  intro y hy
  have c : a.cost ≤ a.A := by price [a.ask_bid, u.room, u.ask]
  have slack : Geod.fee a.B + 10 * a.cost ≤ a.A := by
    unfold Geod.fee; price [a.ask_bid, u.room, u.ask]
  have k : Geod.fee a.B ≤ a.A := by price [slack, a.cost_nn]
  have d := mem_disc.mp hy
  have x := a.base.level_high d.fst
  have p := (bend_fair a.base.tip_pos (by price [a.base.weight]) a.base.tip_price _).high_sub
    (x.mono (by price [c, a.base.weight])) x
  have h₂ := (bend_fair zero_lt_one le_rfl ExactPrice.one _).high_sub
    (d.snd.mono u.ask) d.snd
  rw [mem_disc]
  apply High.pair
  · apply high_pi_iff.mpr
    intro i
    fin_cases i
    · exact (d.fst.mono k).apply 0
    · exact (d.fst.mono k).apply 1
    · change High _ (-a.h.ann.atDepth _ - -a.h.ann.atDepth _)
      rw [Ann.atDepth, Ann.atDepth, neg_sub_neg, add_sub_add_left_eq_sub, ← sub_div]
      rw [div_eq_mul_inv]
      exact (p.sub_symm.mul_price a.base.regular.a.inv).mono (by price [slack, a.base.weight])
  · exact h₂.mono (by price [k])

end On

end Panel
end

/-!
## Rendering panel behavior

Modeled trajectories on the working range and the bare rendering globally.
-/

open T.Glide Filter Stave
open ZoomCalc.Cart (size)
variable [Request] [Design] [Block] [Zoom]

namespace Panel

variable (a : Panel)

/-- Render from R. For consistency, always read color and crop from
the stamp, not R. -/
abbrev form (R : Hy (Rig ℝ)) : Hy (Rig ℝ) := ⟨R.h, a.j, a.crop, R.p, R.w, R.τ, R.thread⟩

/-- Everything is ready through raw rendering of half ingredients. -/
structure Printed (R : Hy (Rig ℝ)) : Prop extends a.On where
  hall : a.h.Link R.h
  q (e) : Models (a.p.q e) (R.p.q e)
  lead (e) : Models (a.p.lead e) (R.p.lead e)
  table : Table.Link a.h a.p R.p
  ink : a.w.ReadsInk a.j R.w
  thread : a.thread.Link R.thread
  wavelength : Reads a.τ R.τ

variable {a} {R : Hy (Rig ℝ)}

section
omit [Request] [Design] [Block]

private theorem read_bend {v x : K} {w y : Hy ℝ}
    (hv : Reads v w) (hp : v ≠ 0) (hx : Reads x y) :
    Reads (bend K.smoothTransition v x) (bend Real.smoothTransition w y) :=
  let g := hx.div hv hp
  let i := Reads.ofNat (A := K) 3
  hx.mul ((i.add g).smoothTransition.mul (i.sub g).smoothTransition)

private theorem triple {x y z : K} {a b c : Hy ℝ}
    (hx : Reads x a) (hy : Reads y b) (hz : Reads z c) :
    Reads ![x, y, z] ![a, b, c] := by
  intro i; fin_cases i
  exact hx
  exact hy
  exact hz

private theorem square {w x y z : K} {a b c d : Hy ℝ}
    (hw : Reads w a) (hx : Reads x b) (hy : Reads y c) (hz : Reads z d) :
    Reads !![w, x; y, z] (fun [UIdx] => !![a, b; c, d]) := by
  intro i j; fin_cases i <;> fin_cases j
  exact hw
  exact hx
  exact hy
  exact hz

private theorem mix_reads {x y : Mat2 K} {a b : Hy (Mat2 ℝ)}
    (hx : Reads x a) (hy : Reads y b) : Reads (mix x y) (mix a b) :=
  let k : Reads xᵀ aᵀ := fun i j => hx j i
  (k.matMul hy).matMul hx

end

theorem atDepth_models {b : Hy (Ann ℝ)} (k : a.h.ann.Link b) :
    Models a.h.ann.atDepth b.atDepth :=
  fun _ _ _ hx => k.pdag.add (hx.div k.a a.base.regular.a.pos.ne')

theorem slope_models {b : Hy (Ann ℝ)} (k : a.h.ann.Link b) : Models a.ω (slope b) :=
  fun _ _ _ hx => (k.uz.add (((atDepth_models k).reads_univ hx).mul k.vz)).div k.ut
    a.base.regular.ut.pos.ne'

namespace Printed
local notation "f" => a.form R
variable (u : a.Printed R)
include u

theorem slope : Models a.ω (f).ω := slope_models u.hall.ann

theorem rise : Models a.rise (f).rise :=
  fun _ _ _ hx => u.hall.ann.a.mul ((hx 2).neg.sub u.hall.ann.pdag)

theorem trim : Models a.trim (clip (f).h Real.smoothTransition) :=
  fun _ _ _ hz =>
  let hx := read_bend (u.hall.d.pow _) a.base.tip_pos.ne' (u.rise.reads_univ hz.fst)
  let hp := (atDepth_models u.hall.ann).reads_univ hx
  (triple (hz.fst 0) (hz.fst 1) hp.neg).pair (read_bend .one one_ne_zero hz.snd)

theorem read_port : Reads a.knob.port (f).knob.port :=
  u.hall.d.pow _

private theorem chirp (m : Model) :
    Reads (a.p.chirp m) ((f).p.chirp m) := by
  cases m
  · exact square u.table.knob .zero .zero .one
  · exact square u.table.knob .zero .zero .one
  · exact square u.table.knob .zero (Reads.one.div (.ofNat 5) (by norm_num)) .one

theorem presets :
    Reads a.knob.q (f).knob.q ∧ Reads a.knob.p (f).knob.p := by
  have i := (u.chirp a.m).inv_mat (a.scene false).low_D.ne_zero
  have Q := u.hall.d.pow (s 607)
  have m := (Q.neg.mul (u.hall.d.pow (s 606))).div (.ofNat 2) (by norm_num)
  exact ⟨mix_reads i (square .zero .zero .zero Q), mix_reads i (square .zero m m .zero)⟩

theorem ink_axial : Reads a.ink.axial (f).ink.axial :=
  (u.ink.ink a.crop).axial

private theorem paint :
    Models a.tick ((f).ink.tick (f).tape a.shade) ∧
    Models a.lag ((f).ink.lag (f).tape a.shade) ∧
    Models a.tilt (f).tilt := by
  obtain ⟨_, _, _, k, e⟩ := u.ink.spec a.crop
  have g := u.phase
  have h := u.ink.ink a.crop
  unfold tick lag Rig.tilt Wheel.tilt Rig.tape at *
  rw [e] at h g ⊢
  exact ⟨h.tick k, h.lag k, h.tilt k u.slope g⟩

theorem gain_link : Models a.gain (f).gain :=
  fun _ _ _ hx => ((u.paint.2.2.reads_univ hx).mul u.ink_axial).div
    (u.table.axial.reads_univ hx) (a.axial_ne _)

theorem tile_link : Models a.fringe.tile (f).fringe.tile :=
  fun _ _ _ h => (u.ink_axial.mul (h 0)).add
    ((u.paint.1.reads_univ (u.rise.reads_univ h)).mul (h 1))

theorem base_link : Models a.fringe.base (f).fringe.base :=
  fun _ _ _ h => (u.paint.2.1.reads_univ (u.rise.reads_univ h)).neg.mul (h 1)

theorem tilt_link : Models a.fringe.tilt (f).fringe.tilt :=
  fun _ _ _ h => u.paint.2.2.reads_univ (u.rise.reads_univ h)

theorem fine_reads : Fine a.B R.τ :=
  ⟨_, _, u.wavelength, u.τ, by price [u.pitch, u.bid_pos], by price [u.pitch, u.bid_pos]⟩

variable {v : K} {g : Hy (Background ℝ)}

theorem launch (e) :
    Models (a.guide e (a.g v)).j ((f).guide e g).j :=
  fun _ _ _ h =>
    let x := u.rise.reads_univ h
    ((u.gain_link.reads_univ x).mul (u.table.axial.reads_univ x)).smul
      (triple .one (u.slope.reads_univ x).neg .zero)

theorem guide (hg : Models (a.g v) g) (e z) :
    (a.guide e (a.g v)).Models a.B ((f).guide e g) z where
  q := (u.q _).mono (subset_univ _)
  lead := (u.lead _).mono (subset_univ _)
  j := (u.launch _).mono (subset_univ _)
  g _ _ := hg.mono (subset_univ _)

variable [ArcTheory] [ElemTheory] [Geod.Theory]

theorem window_reads (hg : Models (a.g v) g) (e) :
    Models (a.half e v).win.pos ((f).raw e g).win.pos :=
  fun z _ _ h =>
    ((u.ready (a.trim_works z) e v).ride_reads (u.guide hg e _) u.fine_reads
      (u.trim.reads_univ h)).fst

theorem render (hg : Models (a.g v) g) (e) :
    (a.half e v).BareRender ((f).raw e g) where
  hit := .of_forall rfl
  tau := u.wavelength
  port := u.read_port
  window := u.wavelength
  origin := Reads.zero
  metric := hg
  guide_q := u.q e
  guide_lead := u.lead e
  guide_j := u.launch e
  tile := u.tile_link
  base := u.base_link
  tilt := u.tilt_link
  focus := ModelsOn.const .zero
  bias := ModelsOn.const .zero
  pos := u.window_reads hg e
  q := ModelsOn.const u.presets.1
  p := ModelsOn.const u.presets.2
  knit := u.thread.knit
  fine := ModelsOn.const .zero

theorem lifts_window (e) :
    Lifts (fun z : K × Coord K => (a.half e z.1).win.pos z.2) := by
  obtain ⟨g, hg⟩ := u.joint.lifts
  refine ⟨fun z => ((f).raw e (fun x => g (z.1, x))).win.pos z.2, ?_⟩
  intro z _ Z hz
  exact (u.window_reads (v := z.1) (g := fun x => g (Z.1, x))
    (fun _ _ _ hx => hg.reads_univ (hz.fst.pair hx)) e).reads_univ hz.snd

end Printed

end Panel

/-!
## Setting up the analytic platform

Shooting through joint changes of snapshot and ray.
The clip has put the windows into working range for the shots.
-/

namespace Panel

omit [Request] [Design] [Block] in
theorem fair_snd {X : Type} [Prices X] [Arcs X] {f : Launch K → X}
    {p l} (h : FairZ p l f) (v : K) : FairZ p (v, l) (f ∘ Prod.snd) :=
  ⟨h.nonneg, h.hol.comp (.snd .id) (fun _ hx => (mem_disc.mp hx).snd),
   fun _ hx => h.bound _ (mem_disc.mp hx).snd⟩

variable {a : Panel}

namespace On
variable (u : a.On)
include u

/-- Joint metric criterion just from safety of one ray and the
joint nominal bounds. -/
theorem jointMetric [GenericTheory] {h : Scale} {v z s}
    (k : Safe a.B h (a.g v) z s) :
    JointMetric a.B a.g v (fun t => (Geod.track (a.g v) z s t).1) where
  lifts v' _ := (u.air v').width.lifts.mono (subset_univ _)
  fair t ht := by
    obtain ⟨b, r, l, w, _, wr⟩ := k.tank
    refine ⟨k.nonneg, u.joint.hol _, ?_⟩
    rintro ⟨v', x⟩ hy
    have d := (mem_disc.mp hy).snd
    rw [Prod.snd_sub] at d
    have g : size (a.g v x) ≤ K.real b :=
      (w.bounds ht ((lt_of_abs_lt ((Cart.high_size.mpr d).abs_lt wr)).le.trans
        (abs_of_pos (mul_pos w.pos_r w.pos_x)).le)).val
    have p : Price 0 (a.g v x) := Cart.price_size.mp
      ((Price.real b).of_le (Cart.size_nonneg _) g)
    rw [← sub_add_cancel (a.g v' x) (a.g v x)]
    exact ((u.drift _ _ _).add p).mono (by price [k.nonneg])

variable [ArcTheory] [ElemTheory] [GenericTheory]

theorem guide_joint {z} (k : a.Works z) (e v) :
    Guide.Joint a.B (fun v => a.guide e (a.g v)) v z :=
  ⟨fair_snd (u.ready k e v).wide v, u.jointMetric (u.ready k e v).safe⟩

variable [Geod.Theory]

theorem shot_joint {z} (k : a.Works z) (e v) :
    Hol (fun y : K × Coord K => (a.guide e (a.g y.1)).Z y.2) (disc (Geod.fee a.B) (v, z)) :=
  let p := ((u.ready k e v).ride_joint (d := fun v => a.guide e (a.g v))
    (u.guide_joint k e v)).hol.fst.fst
  (p.add (.const ((a.guide e (a.g v)).Z z))).congr fun _ _ => sub_add_cancel _ _

theorem hol_window (e x) :
    Hol (fun z : K × Coord K => (a.half e z.1).win.pos z.2) (disc a.A x) := by
  have snd : MapsTo Prod.snd (disc a.A x) (disc a.A x.2) :=
    fun _ h => (mem_disc.mp h).snd
  have p : Geod.fee a.B ≤ a.A := by unfold Geod.fee; price [a.ask_bid, u.bid_pos]
  refine (u.shot_joint (a.trim_works x.2) e x.1).comp
    (Hol.id.fst.pair ((u.trim_hol _).comp (.snd .id) snd)) ?_
  intro y hy
  exact ((mem_disc.mp hy).fst.mono p).pair (u.trim_disc _ (snd hy))

end On

namespace Funded

theorem fit (u : a.Funded) (e v) : (a.half e v).BaseFit a.G where
  hit := rfl
  origin := rfl
  window := rfl
  tau_pos := u.τ_pos
  tau := u.τ
  port := u.port.symm
  port_pos := pow_pos a.base.dial.1 _
  port_small := by
    change a.h.d ^ s 611 ≤ _
    ksolve (dial := a.base.dial) []
  port_low := (a.base.at_power _).low.mono
    (le_min (show _ ≤ a.A by price [a.ask_bid, u.room, a.base.weight])
      (by price [u.offset, a.base.weight]))
  plain k := Bool.noConfusion (u.tile.symm.trans k)
  bias _ := Price.zero

end Funded

namespace Printed
variable [ElemTheory] [ArcTheory] {R : Hy (Rig ℝ)} (u : a.Printed R)
include u

theorem uniform_gain : UniformZ (a.B / 10 ^ 10) a.gain :=
  ⟨u.gain_link.lifts, fun x =>
    (u.fabric_postage x).fst.mono (disc_anti (by price [u.bid_pos]))⟩

private theorem fabric_joint (x : K × Launch K) :
    Hol (fun z : K × Launch K => a.fabric (a.rise z.2)) (disc a.B x) :=
  (u.fabric_postage _).comp ((a.rise_hol univ).comp (.snd .id) (mapsTo_univ ..))
    (fun y hy => disc_anti (by price [u.bid_pos])
      (a.rise_disc a.B x.2 (mem_disc.mp hy).snd))

theorem platform [GenericTheory] [Geod.Theory] (e) : Half.Platform a.G (a.half e) where
  tau _ _ := Eq.refl a.τ
  guide_q := (u.q e).lifts.comp (.snd .id) (mapsTo_univ ..)
  guide_lead := (u.lead e).lifts.comp (.snd .id) (mapsTo_univ ..)
  guide_j := (u.launch (v := 0) (g := 0) e).lifts.comp (.snd .id) (mapsTo_univ ..)
  tile := ⟨u.tile_link.lifts.comp (.snd .id) (mapsTo_univ ..), fun x =>
    ((Hol.const a.ink.axial).mul (Hol.id.snd.apply 0)).add
      ((u.fabric_joint x).snd.snd.fst.mul (Hol.id.snd.apply 1))⟩
  base := ⟨u.base_link.lifts.comp (.snd .id) (mapsTo_univ ..), fun x =>
    (u.fabric_joint x).snd.snd.snd.neg.mul (Hol.id.snd.apply 1)⟩
  tilt := ⟨u.tilt_link.lifts.comp (.snd .id) (mapsTo_univ ..), fun x =>
    (u.fabric_joint x).snd.fst⟩
  focus := ⟨.const _, fun _ => .const _⟩
  bias := ⟨.const _, fun _ => .const _⟩
  pos := ⟨u.lifts_window e, u.hol_window e⟩
  q := ⟨.const _, fun _ => .const _⟩
  p := ⟨.const _, fun _ => .const _⟩
  knit := a.thread.uniform_knit
  fine := ⟨.const _, fun _ => .const _⟩

end Printed

end Panel

/-!
## Fringe at a label

Active strips give the exact calibration inputs at the launches and
the probe has the bid width even under unbounded translations
in the Killing coordinates, thanks to exact linearity through discs.
-/

namespace Panel

variable (a : Panel)

/-- State shared along a strip. -/
def pitch (c : K) : Scene.Pitch := ⟨a.σ c, a.ink.axial, a.ink.time c, a.ink.slip c⟩

abbrev line (c : K) := a.w.grid a.j c
def offset (c : K) (l : Launch K) := -(a.ink.slip c) * l 1

namespace On
variable {a} (u : a.On)
include u

theorem slope {x} (hx : |x| ≤ tip a.h) : |a.ω x| ≤ toll a.h := by
  let b := a.h.ann
  have p := a.base.into (p := b.atDepth x) (by
    rw [a.h.ann.x_atDepth a.base.regular.a.pos.ne']
    ksolve [hx])
  have level : |b.atDepth x| ≤ (a.h.d ^ s 601)⁻¹ := by
    unfold b at *
    have q : |a.h.ann.p₀| ≤ (a.h.d ^ s 600)⁻¹ := by
      exact u.pitch_zero.trans (inv_anti₀ (pow_pos a.base.dial.1 _)
        (pow_le_of_le_one a.base.dial.1.le (by ksolve [a.base.dial.2]) (s_pos (by decide)).ne'))

    ksolve (dial := a.base.dial) [p, q, a.base.coarse.wide.2]
  have uz := a.base.coarse.uz
  have vz := a.base.coarse.vz
  have t : |b.uz + b.atDepth x * b.vz| ≤ (a.h.d ^ s 602)⁻¹ := by
    apply (abs_add_le ..).trans
    rw [abs_mul]
    unfold b at *
    ksolve (dial := a.base.dial) [uz.1, uz.2, vz.1, vz.2, level]
  unfold Rig.ω Fly.slope toll
  rw [abs_div]
  unfold b at t
  ksolve (dial := a.base.dial) [t, a.base.coarse.ut.1]

variable {c x : K}

theorem sigma_pos (h : a.guard x c) : 0 < a.σ c :=
  mul_pos (u.tight h).1 u.phase.pos

theorem sigma_low (h : a.guard x c) : Low a.B (a.σ c) :=
  ((u.center_price h).2.mul u.slip.low).mono (by price [u.bid, u.depth])

theorem lag (h : a.guard x c) :
    a.σ c / 2 ≤ |a.ink.slip c| ∧ |a.ink.slip c| ≤ 2 * a.σ c := by
  have p := u.sigma_pos h
  have g := u.phase.slip h.1 h.2.1
  rw [mul_comm a.μ c] at g
  change |a.ink.slip c - a.σ c| ≤ a.σ c / 10000 at g
  generalize a.σ c = y at *
  ksolve [p, g]

theorem sigma_le (h : a.guard x c) : a.σ c ≤ 1 :=
  (mul_le_of_le_one_left
    u.phase.pos.le ((u.center h).2.trans (by unfold tip; ksolve (dial := a.base.dial) []))).trans (pow_le_one₀ u.pos.le (by ksolve [u.half]))

theorem tick_bound (h : a.guard x c) : |a.ink.time c| ≤ (a.h.d ^ s 604)⁻¹ := by
  have k := (u.quantized.time h.1 h.2.1).close.trans u.small.le
  have b := u.slope (x := c) (by ksolve [(u.tight h).1, (u.center h).2])
  unfold toll at b
  have m : |a.ω c * a.ink.axial| ≤ (a.h.d ^ s 603.2)⁻¹ := by
    rw [abs_mul]
    ksolve (dial := a.base.dial) [b, u.ink]
  rw [mul_comm a.μ c] at k
  change |_ - (a.σ c - _)| ≤ _ at k
  have s₀ := u.sigma_pos h
  have s₁ := u.sigma_le h
  generalize a.σ c = y, a.ω c * a.ink.axial = z at *
  ksolve (dial := a.base.dial) [k, m, s₀, s₁]

theorem coeff (h : a.guard x c) :
    Price (-a.B) a.ink.axial ∧ Price (-a.B) (a.ink.time c) ∧ Price (-a.B) (a.ink.slip c) :=
  ⟨((a.base.at_power _).inv.price.of_abs_le (u.ink.trans (le_abs_self _))).mono
      (by price [u.room, a.base.weight]),
   ((a.base.at_power _).inv.price.of_abs_le ((u.tick_bound h).trans (le_abs_self _))).mono
      (by price [u.room, a.base.weight]),
   ((Price.ofNat 2).of_abs_le ((u.lag h).2.trans
      ((mul_le_of_le_one_right (by norm_num) (u.sigma_le h)).trans (le_abs_self _)))).mono
      (by price [u.bid_pos])⟩

variable {l k : Launch K}

theorem jets (h : a.guard (a.rise l) c) (hk : k ∈ disc a.B l) :
    a.w.Jets a.h.ann a.p a.crop a.j (a.rise k) c :=
  Wheel.jets u.phase
    (h.shift u.good (by ksolve []) (by ksolve [])
      (u.fine_width ((a.base.level_high hk).mono (by price [u.bid_pos]))))
    (a.axial_ne _)

theorem d_tile (h : a.guard (a.rise l) c) (hk : k ∈ disc a.B l) (v) :
    difZ a.fringe.tile k v = a.line c v := by
  have p : HasDifZ (a.line c) k v (a.line c v) := by
    simpa only [zero_mul, zero_add] using!
      ((HasDifZ.const a.ink.axial).mul ((HasDifZ.id (x := k) (v := v)).apply 0)).add
      ((HasDifZ.const (a.ink.time c)).mul (HasDifZ.id.apply 1))
  refine (p.congr ?_).difZ
  filter_upwards [disc_mem_nhdsZ a.B] with x hx
  exact (u.jets h (High.sub_trans hx hk)).tile.symm

theorem d_base (h : a.guard (a.rise l) c) (hk : k ∈ disc a.B l) (v) :
    difZ a.fringe.base k v = -(a.ink.slip c) * v 1 := by
  have p : HasDifZ (a.offset c) k v (a.offset c v) := by
    simpa only [zero_mul, zero_add] using!
      (HasDifZ.const (-(a.ink.slip c))).mul ((HasDifZ.id (x := k) (v := v)).apply 1)
  refine (p.congr ?_).difZ
  filter_upwards [disc_mem_nhdsZ a.B] with x hx
  exact (u.jets h (High.sub_trans hx hk)).base.symm

theorem phase_line (h : a.guard (a.rise l) c) (hk : k ∈ disc a.B l) (e g) :
    (a.guide e g).j k =
      grad3 a.fringe.base k + a.fringe.tilt k • grad3 a.fringe.tile k := by
  have b : grad3 a.fringe.base k = ![0, -a.ink.slip c, 0] := by
    ext i
    rw [grad3, u.d_base h hk]
    fin_cases i <;> simp
  have t : grad3 a.fringe.tile k = ![a.ink.axial, a.ink.time c, 0] := by
    ext i
    rw [grad3, u.d_tile h hk]
    fin_cases i <;> simp [line, Wheel.grid]
  rw [b, t]
  exact (u.jets h hk).phase

theorem tile_sub (h : a.guard (a.rise l) c) (hk : k ∈ disc a.B l) :
    a.fringe.tile k - a.fringe.tile l = a.line c (k - l) := by
  have kl : a.fringe.tile l = a.line c l := (u.jets h (mem_disc_self ..)).tile
  have kk : a.fringe.tile k = a.line c k := (u.jets h hk).tile
  rw [kk, kl]
  simp only [line, Wheel.grid, Pi.sub_apply]; ring

theorem base_sub (h : a.guard (a.rise l) c) (hk : k ∈ disc a.B l) :
    a.fringe.base k - a.fringe.base l = a.offset c (k - l) := by
  have kl : a.fringe.base l = a.offset c l := (u.jets h (mem_disc_self ..)).base
  have kk : a.fringe.base k = a.offset c k := (u.jets h hk).base
  rw [kk, kl]; exact (mul_sub ..).symm

variable [ArcTheory] [ElemTheory]

theorem hol_tilt (l) : Hol a.fringe.tilt (disc a.B l) :=
  (((u.fabric_postage _).comp (a.rise_hol _) (a.rise_disc _ l)).mono
    (disc_anti (by price [u.bid_pos]))).snd.fst

theorem probe (h : a.guard (a.rise l) c) :
    FairZ a.B l (a.fringe.probe (a.fringe.tile l) (a.fringe.base l)) := by
  refine ⟨u.bid_pos.le, ?_, ?_⟩
  · have d : Hol (fun k => k - l) (disc a.B l) := Hol.id.sub (.const _)
    have t : Hol (fun k => a.line c (k - l)) (disc a.B l) :=
      .add (.mul (.const _) (d.apply 0)) (.mul (.const _) (d.apply 1))
    have b : Hol (fun k => a.offset c (k - l)) (disc a.B l) :=
      .mul (.const _) (d.apply 1)
    exact (t.congr (fun _ hk => (u.tile_sub h hk).symm)).pair
      ((b.congr (fun _ hk => (u.base_sub h hk).symm)).pair
        ((u.hol_tilt l).pair (.const (0, 0))))
  · intro k hk
    obtain ⟨z, t, s'⟩ := u.coeff h
    have d := mem_disc.mp hk
    rw [Fringe.probe, u.tile_sub h hk, u.base_sub h hk]
    refine Price.pair ?_ (.pair ?_ (.pair ?_ (.pair Price.zero Price.zero)))
    · change Price _ (a.ink.axial * (k - l) 0 + a.ink.time c * (k - l) 1)
      zprice [u.bid_pos, z, t, d.apply 0, d.apply 1]
    · unfold offset
      zprice [u.bid_pos, s', d.apply 1]
    · have i : |a.tilt (a.rise k)| ≤ |(2 : K)| := by ksolve [u.small_angle (a.rise k)]
      exact ((Price.ofNat 2).of_abs_le i).mono (by price [u.bid_pos])

theorem fringe (h : a.guard (a.rise l) c) (e v) :
    a.fringe.Ready a.B (a.guide e (a.g v)) l where
  wide := u.probe h
  slope _ hk := u.phase_line h hk _ _
  bias_j := dotProduct_zero _
  bias_tile := by
    rw [u.d_tile h (mem_disc_self ..)]
    change a.line c 0 = 0
    simp [line, Wheel.grid]

variable {z : Coord K}

theorem atSeat [GenericTheory] (k : a.Active c z) (e v) :
    Half.AtSeat a.G (a.half e) v z where
  launch := (u.guide_joint (u.works k) e v).launch
  fringe := ⟨fair_snd (u.probe k.guard) v⟩

omit u [ArcTheory] [ElemTheory] in
private theorem tilt_parallel {v : Launch K} (hv : v 2 = 0) : difZ a.fringe.tilt l v = 0 := by
  apply HasDifZ.difZ
  intro p
  refine ⟨p, fun t _ _ => ?_⟩
  have eq : a.fringe.tilt (l + t • v) = a.fringe.tilt l := by
    change a.tilt (a.rise _) = a.tilt (a.rise _)
    simp only [Rig.rise, level, Pi.add_apply, Pi.smul_apply, hv, smul_zero, add_zero]
  rw [eq, sub_self, smul_zero, sub_self]
  exact Price.zero

omit u [ArcTheory] [ElemTheory] in
theorem kappa (e v z) : ((a.scene e).shaft (a.roll v z)).kappa = 0 := by
  change _ * (difZ a.fringe.tilt _ _ + 0 * _) = 0
  rw [tilt_parallel rfl, zero_mul, zero_add, mul_zero]

theorem strip (k : a.Active c z) (e v) :
    (a.scene e).Strip (a.pitch c) (a.roll v z) where
  toSetUp := u.setUp (u.works k) e v
  pos_σ := u.sigma_pos k.guard
  slip := u.lag k.guard
  tick := u.tick_bound k.guard
  small := (u.small_angle (a.rise z.1)).trans (by ksolve [])
  d_tile := u.d_tile k.guard (mem_disc_self ..)
  launch := (u.jets k.guard (mem_disc_self ..)).phase

theorem matched (k : a.Active c z) (e v) :
    Roll.Matched a.h a.dw a.m a.p e (a.roll v z) where
  board := (u.strip k e v).board
  lap := k.lap
  ready := ⟨u.ready (u.works k) e v, u.fringe k.guard e v, (u.strip k e v).axes⟩
  kappa := kappa e v z
  bias := rfl

omit u [ArcTheory] [ElemTheory] in
theorem overlay (e v) : Overlay (a.half e v).shot (a.guide e (a.g v)) a.fringe :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem book (k : a.Active c z) (e v) :
    (a.scene e).Book (a.roll v z) (a.half e v).shot where
  toOverlay := overlay e v
  toSetUp := (u.strip k e v).toSetUp
  matched := u.matched k e v
  pos := u.window k e v
  q := rfl
  p := rfl

end On

end Panel

/-!
## Running sharply

Small arcs in a quiet strip satisfy the lens protocol, when the
depth movements are also small in relative terms.
-/

namespace Panel

abbrev drift (a : Panel) := 40 * a.δ
abbrev net (a : Panel) := 8 * a.δ

/-- Arc through a quiet strip. -/
structure Spin (a : Panel) (v : K → K) (c : K) (z : Spark.Label) : Prop where
  label : Spark.Soft a.drift z
  relative : Spark.Soft a.drift (fun t => a.rise (z t).1 / a.rise (z 0).1)
  quiet : ∀ t ∈ delta, ∀ x, |a.h.level x| ≤ 1.1 * a.rise (z t).1 →
    a.g (v t) x = a.h.ann.gCart x
  active : ∀ t ∈ delta, a.Active c (z t)

namespace On
variable {a : Panel} (u : a.On)
include u

theorem rise_price {x c p} (h : a.guard x c) (hp : ExactPrice p c) :
    ExactPrice p x := by
  have b := u.tight h
  have k : Price p (c + c) := hp.price.add hp.price
  exact ⟨k.of_abs_le (by ksolve [b]), (u.frac h hp.low).of_abs_le (by ksolve [b])⟩

theorem rise_pos {x c} (h : a.guard x c) : 0 < x :=
  by ksolve [u.tight h]

variable [ArcTheory] [ElemTheory]

/-- Restrict gain to relative coordinates. -/
theorem relative {x c} (h : a.guard x c) :
    FairZ (16 * a.δ) (1 : K) (fun y => a.gain (y * x)) := by
  obtain ⟨p, k⟩ := exists_exact (u.tight h).1.ne'
  have i := (u.rise_price h k).price
  refine ⟨by price [u.depth], (u.fabric_sharp h k.low).fst.comp (Hol.id.mul (.const x)) ?_,
    fun _ _ => (u.gain_price _).mono (by price [u.depth])⟩
  intro y hy
  have v := (mem_disc.mp hy).mul_price i
  rw [sub_mul, one_mul] at v
  exact v.mono (by price [])

variable {v : K → K} {c : K} {z : Spark.Label}
variable (k : a.Spin v c z)
include k

theorem strength_move {t} (ht : t ∈ delta) : High a.net (a.speed (z t) - a.speed (z 0)) := by
  have h := (k.active 0 High.zero).guard
  have x := k.relative.2 t ht
  dsimp only at x
  rw [div_self (u.rise_pos h).ne'] at x
  have p := (u.relative h).high_sub (x.mono (by price [u.depth])) x
  rw [div_mul_cancel₀ _ (u.rise_pos h).ne', one_mul] at p
  exact p.mono (by price [])

theorem arc {d} (hd : High a.B d) :
    Arc (fun t => a.fabric (a.rise ((z t).1 + d))) := by
  have h := (k.active 0 High.zero).guard
  obtain ⟨p, m⟩ := exists_exact (u.tight h).1.ne'
  have l : p ≤ a.reserve := le_of_not_gt fun g => (u.center_price h).2 (m.price.high g)
  refine (u.fabric_sharp h m.low).arc
    ((a.rise_hol univ).arc (k.label.1.fst.add (.const d)) (mapsTo_univ ..)) ?_
  intro t ht
  have x := (k.relative.2 t ht).mul_price (u.rise_price h m).price
  dsimp only at x
  rw [sub_mul, div_mul_cancel₀ _ (u.rise_pos h).ne', div_mul_cancel₀ _ (u.rise_pos h).ne'] at x
  have s := a.base.level_high (show High a.B ((z t).1 + d - (z t).1) by simpa using hd)
  exact (s.mono (by price [l, u.bid, u.depth])).sub_trans (x.mono (by price [u.depth]))

theorem calm (e t) (ht : t ∈ delta) : (a.scene e).Calm (a.roll (v t) (z t)) :=
  let s := k.active t ht
  let h := s.guard
  let l := u.frac h (u.center_price h).2
  ⟨(u.strip s e _).toSetUp,
    show 10 * a.cost ≤ a.B by price [u.room, u.bid_pos],
    u.rise_pos h, show Low (a.B / 2) (a.rise (z t).1) from
      (l.mono (by price [u.bid_pos])).of_abs_le (by ksolve []),
    fun {x} => k.quiet t ht x⟩

theorem drive (e) : (a.scene e).Drive a.net a.B (fun t => a.roll (v t) (z t)) where
  width _ := rfl
  pair {t} ht := ⟨u.calm k e t ht, u.calm k e 0 High.zero,
    (k.label.2 t ht).mono (by price [u.depth]), u.strength_move k ht,
    show 10 * a.cost ≤ a.net by price [u.δ, u.depth]⟩
  arc := k.label.1
  speed _ hd := (u.arc k hd).fst

theorem fringe_arc (e) :
    Fringe.Along a.B (fun _ => a.fringe) (fun t => a.guide e (a.g (v t))) z where
  ready t ht := u.fringe (k.active t ht).guard _ _
  launch d hd := by
    have h := ((Arc.const (a.line c d)).pair
      ((Arc.const (a.offset c d)).pair
        ((u.arc k hd).snd.fst.pair (Arc.const ((0 : K), (0 : Launch K))))))
    refine h.congr ?_
    intro t ht
    have m : (z t).1 + d ∈ disc a.B (z t).1 := by simpa [mem_disc] using hd
    dsimp only
    rw [Fringe.probe, u.tile_sub (k.active t ht).guard m,
      u.base_sub (k.active t ht).guard m, add_sub_cancel_left]
    rfl

theorem protocol [GenericTheory] [LensTheory] [Geod.Theory] (e) :
    Protocol a.G (fun t => (a.half e (v t)).shot) z :=
  LensTheory.protocol (u.drive k e).along (u.fringe_arc k e)
    (fun _ _ => overlay e _) (by unfold Geod.fee; price [u.pitch, u.bid_pos])

end On

end Panel

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Fly.Bobbin.spindle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Bobbin
