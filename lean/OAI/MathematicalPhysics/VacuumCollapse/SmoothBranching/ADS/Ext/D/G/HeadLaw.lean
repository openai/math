module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Roll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Record
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Print
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Picture

/-!
# Transition waves — pitch certificate

The high-level interface in addition to `Bite` and `Radio`; see ADS `dann`
and F.C2. A supplier takes only the menu, annulus and
annual parameters; in particular no state, target, or wave ticket.
The purpose is to supply the phases, deck rules, gauges and
frequency/arithmetic properties, not yet the waves.

The printing recipes here reuse those of ordinary palettes. Note:

* the optical shim is chosen to give a specified ratio of half longitudinal
  to unperturbed axial numerator in units of q, **with** the conserving weights. Then
  the repair leaves the longitudinal part *exactly* as decided.
* sectors of one color share velocity and payment data; slope rounding
  is per sector.
* the colors differ in pitch, frequencies and calibration matrices,
  but use the same paints.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
namespace Head
open Classical

open Ultra ZoomCalc DSL D.Geo DSL.Geo T.Glide
open scoped Matrix

variable [Request] [Design] [Forecast] {m : Menu}

/-- Address of a pool in the paint layout convention. -/
def printAt : Pool m → Pen.Print.Shape (Spice.optic m + 1) (Spice.samples m)
  | .solo i => .solo i
  | .stress d pol => .phys d (fun i => if pol i then 1 else 0)
  | .pole L r pol => .optic L r (fun i => if pol i then 1 else 0)

/-- Axial numerator of a half, before perturbation. -/
def intercept [Pen.Press] : ℝ :=
  let e := Pen.Press.family true
  Pen.momentT e.velocity (Pen.counts e.wt (.half 1)) 0

namespace Roll
open scoped ZoomCalc.ZRead

section
variable {R : Type} [Field R] [Algebra ℝ R] [Pen.Press] (b : Roll m R)

/-- The same paint for every color. Solo pools use one vertex. Physical
transactions use offsets, optical ones line tilts and positive stencil
nodes like the ordinary palettes. -/
def paint (p : Pool m) : Pen.Paint R :=
  Pen.Print.paint b.yaw (b.q * algebraMap ℝ R intercept) b.offset (printAt p)

/-- Paint alignment and rule for the weight at any slot. -/
structure Printed : Prop where
  vel (p) : b.vel p = (b.paint p).t
  ref (p) : b.ref p = (b.paint p).wt
  shift (p) : b.shift p = (b.paint p).D
  weight (h p i k t) :
    b.weight h p i k t =
      k * b.ref p i + Pen.repair (b.paint p).solve (b.money h p k t) i / b.hard h

end

variable [Zoom]

/-- Affinity across the optical stencil (ignoring polarization options). -/
def PoleFamily {X : Type} [Add X] [SMul K X] (F : Pool m → X) : Prop :=
  ∀ L, ∃ u v : X, ∀ (r : Node m) pol, F (.pole L r pol) = u + (r.val + 1 : K) • v

/-- Budget allowing losses to yaw in the moment solver (and to geometry). -/
abbrev yawFee (m : Menu) (f : ℝ) := f * (db m * c 7.5)

/-- Pricing and calibration of the transactions. -/
structure Ink [Pen.Press] (b : Roll m K) (f : ℝ) : Prop where
  printed : b.Printed
  intercept_ne : intercept ≠ 0
  balance (p) : solo p = false → Pen.Balance (b.vel p) (b.ref p) 0
  detuned (p) : solo p = false → ∀ h k t,
    Pen.Balance (b.vel p) (fun i => b.weight h p i k t)
      ((b.hard h)⁻¹ • b.money h p k t)
  paired (L r pol) :
    Pen.momentH (b.ref (.pole L r pol)) = b.q * K.real intercept * (r.val + 1)
  paired_exact (L r pol h k t) :
    let p := Pool.pole L r pol
    Pen.momentH (fun i => b.weight h p i k t) = k * Pen.momentH (b.ref p)
  balanced : b.Balanced
  ref (p i) : ExactPrice 0 (b.ref p i)
  vel (p i) : Price 0 (b.vel p i)
  repair (h p i k t) : Price 0 k → Price 0 (b.plot h t) →
    Price (f * Spice.hard m - yawFee m f) (b.weight h p i k t - k * b.ref p i)
  slot (h p i σ) : Price 0 (b.plot h σ) → ExactPrice 0 (b.weight h p i 1 σ)
  money (h p k t) : Price 0 k → Price 0 (b.plot h t) →
    Price (-(f * (2 * h.band.scale + h.band.chirp))) (b.money h p k t)

/-- Size and coherence of slope corrections. `solo` pools don't need tick
modulation in their vertex phase. -/
structure Marks (b : Roll m K) (f : ℝ) : Prop where
  fix (h y) : Price (-clarity m f) (b.fix h y)
  dot (h p i j y) : Price (-clarity m f) (b.dot h p i j y)
  solo (h v i) : b.dot h (.solo v) i 1 = 0
  solo_pen (h v i k t) : b.pen h (.solo v) i k t = b.pen h (.solo v) i k 0
  family_dot (h i j y) : PoleFamily (fun p => b.dot h p i j y)
  family_weight (h i k t) : PoleFamily (fun p => b.weight h p i k t)
  family_pen (h i k t u) : PoleFamily (fun p => b.pen h p i k t u)

section
variable (b : Roll m K)

/-- Individual boosted phase gradient, normalized by hard frequency. -/
def nib (h : Hue m) (p : Pool m) (i : Fin 24) (k t : K) (a : Coord K) : K4 :=
  fun j => ![b.alpha^2,b.alpha,b.alpha,1] j *
    difZ (b.vertex h p i k t) a (Wing.unit j) / b.hard h

def jet (h : Hue m) (p : Pool m) (i : Fin 24) (k t : K) (a : Coord K) : K4 :=
  b.weight h p i k t • ray (b.gInv h a) (b.vel p i)

end

/-- Pricing a vertex. In particular the extra longitudinal precision is
useful when working near off-shell optical poles. -/
structure Clean (b : Roll m K) (f : ℝ) (h : Hue m) (p : Pool m) (i : Fin 24)
    (k t : K) (a : Coord K) : Prop where
  price : Price 0 (b.nib h p i k t a)
  bound : Price (f * Spice.dilation m - aperture f h)
    (b.nib h p i k t a - b.jet h p i k t a)
  longitude : Price (2 * (f * Spice.dilation m) - aperture f h)
    (b.nib h p i k t a 0 - b.weight h p i k t)
  ruling : b.nib h p i k t a 3 = b.jet h p i k t a 3

structure Script (b : Roll m K) (f : ℝ) : Prop where
  vertex (h p i k t a) : b.Lit h a →
    Hol (b.vertex h p i k t) (disc (aperture f h) a)
  nib (h p i k t a) : b.Lit h a →
    Hol (b.nib h p i k t) (disc (aperture f h) a)
  nib_lifts (h p i) :
    LiftsOn (fun u : (K × K) × Coord K => b.nib h p i u.1.1 u.1.2 u.2) {u | b.Lit h u.2}
  clean (h p i k t a) : Price 0 k → Price 0 (b.plot h t) → b.Lit h a →
    b.Clean f h p i k t a
  family (h i k t a) : b.Lit h a → PoleFamily (fun p => b.nib h p i k t a)

/-- Scaled meridian frame at a pocket point, in Cartesian coordinates.
Columns as in `Frame`. Use when the point is in the pocket band. -/
def meridian (b : Roll m K) (A : Ann K) (u : K4) : Geo.Mat K :=
  (T.Glide.jac A.pocketChart u * Geo.frame (A.gPocket u) false) *
    Matrix.diagonal ![1,b.pitch^2,b.pitch,b.pitch]

/-- Difference of packets is a period at this hue. Mask in turns;
old and new packet arguments to `penMask` don't include W. -/
structure Seam (b : Roll m K) (h : Hue m) (u v : Packet K) : Prop where
  mask : IntK (b.penMask h u.1 u.2.1 - b.penMask h v.1 v.2.1)
  vertex (p i k t) : IntK k → IntK t →
    Turn (b.pen h p i k t u - b.pen h p i k t v)

namespace Seam
variable {b : Roll m K} {h : Hue m}

section
omit [Request] [Design] [Forecast]

theorem phase_eq {x y : K} (t : Turn (x-y)) : KC.phase x = KC.phase y := by
  have p : 2 * K.pi ≠ 0 := mul_ne_zero two_ne_zero K.pi_pos.ne'
  have j := IntK.wave_eq_one t
  rw [KC.wave, mul_div_cancel₀ _ p, KC.phase_sub, div_eq_one_iff_eq (KC.phase_ne_zero _)] at j
  exact j

private theorem turn_sum {ι : Type} (s : Finset ι) {u : ι → K} (w : ∀ i, Turn (u i)) :
    Turn (∑ i ∈ s, u i) := by
  unfold Turn at *
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s n r =>
    rw [Finset.sum_insert n, add_div]
    exact (w _).add r

private theorem full {k : Label K} (hi : ∀ i, IntK (k i)) (i) : IntK (k.full i) := by
  refine Fin.lastCases ?_ ?_ i
  · rw [Label.full_last]; exact .zero
  · intro j; rw [Label.full_castSucc]; exact hi j

private theorem fill {k l : Label K} (hi : ∀ i, IntK (l i)) (i) : IntK (k.fill l i) := by
  apply (full hi i).add
  unfold Label.atLast
  split
  · exact (hi _).neg
  · exact .zero

end

theorem line {u v} (r : b.Seam h u v) (d : Hard m K)
    (k : ∀ p i, IntK (d.knot p i)) (t : ∀ p i, IntK (d.tick p i)) :
    Turn (b.line h u d - b.line h v d) := by
  simp only [Roll.line, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_sub_distrib]
  exact turn_sum _ fun p => turn_sum _ fun i => r.vertex p i _ _ (full (k p) i) (full (t p) i)

variable {a c : Coord K} (r : b.Seam h (b.packet h a) (b.packet h c))
include r

theorem music (d : Hard m K) (k : ∀ p i, IntK (d.knot p i)) (t : ∀ p i, IntK (d.tick p i)) :
    Turn (b.music h d a - b.music h d c) :=
  r.line d k t

theorem song (d : Hard m K) (k : ∀ p i, IntK (d.knot p i)) (t : ∀ p i, IntK (d.tick p i)) :
    Turn (b.song h d a - b.song h d c) := by
  simp only [Roll.song, ← Finset.sum_sub_distrib]
  exact turn_sum _ fun p => turn_sum _ fun i => r.vertex p i _ _ (fill (k p) i) (fill (t p) i)

theorem sing {s} {f} (hs : b.Range f s) (red) : b.sing s red h a = b.sing s red h c := by
  unfold Roll.sing
  split
  · exact phase_eq (r.song _ (hs.hard h).1.int_knot (hs.hard h).1.int_tick)
  · rw [KC.wave_eq_wave_iff, ← mul_sub]
    exact (hs.mask h).1.mul r.mask

end Seam

section
variable (w : Roll m ℝ)

def pingR (h : Hue m) (x : Vec ℝ) : ℂ :=
  let t := (w.wing h).chart
  ∑ j, (t.share j x : ℂ) *
    Complex.exp (((2 * Real.pi * w.mask h (t.back j x).1 : ℝ) : ℂ) * Complex.I)

def loopR (r : Score m ℝ) (h : Hue m) (x : Vec ℝ) : ℂ :=
  let t := (w.wing h).chart
  ∑ j, (t.share j x : ℂ) *
    Complex.exp ((w.music h (r.hard h) (t.back j x) : ℂ) * Complex.I)

def additiveR (r : Score m ℝ) (x : Vec ℝ) : ℂ := ∏ h ∈ r.pegs, w.loopR r h x

end

namespace Copy
variable {b : Roll m K} {w : Hy (Roll m ℝ)} (c : b.Copy w)
include c

theorem ping (h) : Models (b.ping h) (w.pingR h) := by
  unfold Roll.ping chart pingR
  zread [c.mask h, (c.wing h).chart.back, (c.wing h).chart.share]

variable {s : Score m K} {r : Hy (Score m ℝ)} (k : s.Key r)
include k

theorem loop (h) : Models (b.loop s h) (w.loopR r h) := by
  unfold Roll.loop chart loopR
  zread [c.music h (k.hard h), (c.wing h).chart.back, (c.wing h).chart.share]

theorem additive : Models (b.additive s) (w.additiveR r) := by
  intro x _ a ha
  have l := prod_cast s.pegs (fun h => c.loop k h (Set.mem_univ _) ha)
  exact l.congr (k.pegs.mono fun e => by rw [e]; rfl)

end Copy

/-- Through model on the counter-ray column (index 1) of the meridian frame.
Like `listen`, this uses only the knots when there are hard colors, only the first
mask term otherwise. -/
def eye {R : Type} [Field R] (b : Roll m R) (s : Score m R) : R :=
  if s.horns.Nonempty then b.phys * b.pitchNormal s 0 0
  else if s.pegs.Nonempty then b.phys * b.q * b.pitchExc s 0 0
  else s.mask s.anchor * (b.turn * b.soft s.anchor * b.pitch^2)

/-- Counter-ray readings for a score. -/
structure Seen (b : Roll m K) (f : ℝ) (s : Score m K) : Prop where
  ne : b.eye s ≠ 0
  hard : s.pegs.Nonempty → ExactPrice (-hardFee f s) (b.eye s)
  soft : s.pegs = ∅ → Low (-softFee f s.anchor) (b.eye s) ∧
    Price (-softFee f s.anchor - f * s.anchor.band.cap) (b.eye s)
  face (x N) : b.Live s true x → b.Live s false x → b.Frame f x N →
    let v := (b.eye s)⁻¹ • (Nᵀ *ᵥ b.total s x)
    Price 0 v ∧ Price (tol m f) (v 1 - 1)
  additive (x N) : b.Live s true x → b.Live s false x → b.Frame f x N →
    let v := (b.eye s)⁻¹ • (Nᵀ *ᵥ (b.additiveHz s x + b.mom s false x))
    Price 0 v ∧ Price (tol m f) (v 1 - 1)

theorem Copy.eye {b : Roll m K} {w : Hy (Roll m ℝ)} (c : b.Copy w)
    {s : Score m K} {r : Hy (Score m ℝ)} (k : s.Key r) :
    Reads (b.eye s) (w.eye r) := by
  unfold Roll.eye
  apply read_swap
  · apply ((k.horns.and k.pegs).and k.anchor).mono
    rintro i ⟨⟨p,q⟩,a⟩
    conv_lhs => rw [← p, ← q, ← a]
  · zread [c.phys, c.q, c.pitchNormal k, c.pitchExc k, c.turn,
      c.soft, c.pitch, (k.mask s.anchor).rd]

/-- Rounding key, applicable also when continuing a sector's phase.
The pivot data describe the whole sector, and the center value is on
the spindle lattice. -/
structure Key (b : Roll m K) (h : Hue m) (y : K) : Prop where
  lattice : IntK ((y - (b.spindle h).first) / (b.spindle h).step)
  azim : Price 0 ((b.spindle h).azim (pivot y))
  tilt : ExactPrice 0 ((b.spindle h).tilt (pivot y) 0 0)

/-- Deck conditions. The pocket shifts t,z have angular-turn periods
after conversion (time uses frequency unit one). -/
structure Deck (b : Roll m K) (A : Ann K) : Prop where
  key (h a) : b.Lit h a → b.Key h ((b.spindle h).center a.1)
  period (h y l W t z) : b.Key h y → Turn (t * A.pocketUnit * A.red) →
    Turn (z * A.pocketUnit / 3) →
    b.Seam h (y, l + (b.spindle h).delta y t z, W) (y, l, W)
  duplicate (h a c) : b.Lit h a → (b.chart h).Same a c →
    b.Seam h (b.packet h a) (b.packet h c)

def bufferUnit (m : Menu) (f : ℝ) : K := mon (f * Dial.buffer m)

/-- Complete certificate, apart from assembly-specific fields. -/
structure Well [Pen.Press] (b : Roll m K) (f : ℝ) (A : Ann K) : Prop where
  register : b.Register f
  whole : b.Whole
  time : b.time = 1
  P (h) : b.P h = calibrateP (bufferUnit m f) (b.dur h)
  Q (h) : b.Q h = calibrateQ (b.dur h)
  ink : b.Ink f
  marks : b.Marks f
  script : b.Script f
  deck : b.Deck A
  radio : b.Radio f
  bite : b.Bite f
  seen (s) : b.Range f s → s.play → b.Seen f s
  screen (h a) : b.Lit h a → Price (tol m f) (b.gInv h a - 1)
  frame (u) : u ∈ A.pocketBand → b.Frame f (A.pocketChart u) (b.meridian A u)

end Roll

/-! ## Assembling a roll -/

/-- The raw annual scale of frequency. -/
def baseR (m : Menu) (Y : Almanac ℝ) : ℝ := Y.X ^ m.ratio

/-- Raw price unit in those powers. -/
def feeR (m : Menu) (Y : Almanac ℝ) (p : ℝ) : ℝ := baseR m Y ^ (-p)

variable [Zoom]

/-- Inputs and representatives (with `x` and `f` recording the two
frequency prices). `cost` is the expense of the naked annulus geometry. -/
structure Concert (m : Menu) where
  A : Ann K
  raw : Hy (Ann ℝ)
  Y : Hy (Almanac ℝ)
  x : ℝ
  cost : ℝ
  mzRaw : Hy ℝ

namespace Concert

variable (p : Concert m)

abbrev f : ℝ := p.x * m.ratio

abbrev d : Dial K := (Dial.fees false m p.x p.f).atPrices

structure Ready : Prop where
  pos : 0 < p.x
  page : Ev (p.Y.page = m)
  X : Ev (p.Y.X = stepR (-p.x))
  link : p.A.Link p.raw
  regular : p.A.Regular p.cost
  cost : 0 < p.cost
  buffer : 1e12 * p.cost ≤ p.f * Dial.buffer m

abbrev roll [Flute] : Roll m K := Flute.play m p.raw p.Y p.mzRaw

abbrev punch [Flute] : Hy (Roll m ℝ) := Flute.punch m p.raw p.Y p.mzRaw

def picture (a : Band m) : Picture where
  b := p.A
  d := p.d
  ℓ := mon (p.f * a.scale)
  cost := p.cost
  buffer := p.f * Dial.buffer m
  room := p.f * Dial.room m
  pitch := p.f * pitchFee m
  fee := p.f * a.scale
  k i := K.real (tune (m := m) (toLex (a,i)))
  bRaw := p.raw
  dRaw := p.Y.nextDial
  ℓRaw := feeR m p.Y a.scale
  kRaw i := tune (m := m) (toLex (a,i))

/-- Assembly conclusions. -/
structure Receipt [Camera] [Pen.Press] [Flute] : Prop where
  well : p.roll.Well p.f p.A
  copy : p.roll.Copy p.punch
  spindle (h) : p.roll.spindle h = (p.picture h.band).spindle h.seat
  /-- Shorter axial period when a positive integral multiplier of suitable
  price is supplied. -/
  period (mz : K) : Reads mz p.mzRaw → IntK mz → 1 ≤ mz →
    Price (-(Roll.clarity m p.f) / 10) mz →
    ∀ h y l W t z, p.roll.Key h y → Turn (t * p.A.pocketUnit * p.A.red) →
      Turn (z * p.A.pocketUnit / 3 * mz) →
      p.roll.Seam h (y, l + (p.roll.spindle h).delta y t z, W) (y, l, W)

theorem pitchFee_eq : p.d.pi = mon (p.f * pitchFee m) := by
  have nz : (m.ratio : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (one_pos.trans m.one_lt_ratio))
  apply congrArg mon
  change Depth.pitch p.x = _
  unfold f pitchFee Spice.start Spice.sig Depth.pitch Depth.D0 Depth.U
  field_simp

variable {p}

theorem Receipt.pitch [Camera] [Pen.Press] [Flute] (h : p.Receipt) : p.roll.pitch = p.d.pi :=
  h.well.register.pitch.trans p.pitchFee_eq.symm

theorem Receipt.spindle_dur [Camera] [Pen.Press] [Flute] (h : p.Receipt) (a : Hue m) :
    p.roll.dur a = (p.picture a.band).ℓ :=
  h.well.register.dur _

namespace Ready

variable (r : p.Ready)
include r

theorem f_pos : 0 < p.f :=
  mul_pos r.pos (Nat.cast_pos.mpr (one_pos.trans m.one_lt_ratio))

theorem base : Ev (baseR m p.Y = stepR (-p.f)) := by
  filter_upwards [r.X] with _ x
  rw [baseR, x, stepR_eq, stepR_eq, f, ← neg_mul, Real.rpow_mul_natCast Zoom.pos.le]

theorem dial : Reads p.d p.Y.nextDial := by
  refine (Dial.reads_clock ..).congr ?_
  filter_upwards [r.page, r.X, r.base] with i y z t
  rw [Almanac.nextDial, y, ← t, baseR, z]

theorem fee (q) : Ev (feeR m p.Y q = stepR (p.f * q)) := by
  filter_upwards [r.base] with i t
  rw [feeR, t, stepR_eq, stepR_eq, ← Real.rpow_mul Zoom.pos.le, neg_mul_neg]

theorem read_fee (q) : Reads (mon (p.f * q)) (feeR m p.Y q) :=
  (Reads.mon _).congr ((r.fee q).mono Eq.symm)

theorem picture (a : Band m) : (p.picture a).Ready where
  regular := r.regular
  cost_pos := r.cost
  buffer_ge := r.buffer
  room_ge := by
    change 1e6 * (p.f * Dial.buffer m) ≤ p.f * Dial.room m
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by eprice []) r.f_pos.le
  pitch_ge := by
    change 1e6 * (p.f * Dial.room m) ≤ p.f * pitchFee m
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by eprice []) r.f_pos.le
  fee_ge := by
    change 10 * (p.f * pitchFee m) ≤ p.f * a.scale
    rw [mul_left_comm, pitchFee, mul_div_cancel₀ _ (by norm_num : (10:ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_left a.start_le_scale r.f_pos.le
  χ_pos := mon_pos _
  Δ_pos := mon_pos _
  pi_pos := mon_pos _
  ℓ_pos := mon_pos _
  χ := .mon _
  Δ := .mon _
  pi := by
    change ExactPrice (p.f * pitchFee m) p.d.pi
    rw [pitchFee_eq]
    exact .mon _
  length := .mon _
  angles i := by
    rcases tune_bounds (m := m) (toLex (a,i)) with ⟨lo,hi⟩
    constructor
    · simpa only [map_ofNat] using!
         K.real_strictMono.monotone ((by norm_num : (4:ℝ) ≤ 4.75).trans lo.le)
    · simpa only [map_ofNat] using!
         K.real_strictMono.monotone (hi.le.trans (by norm_num : (4.76:ℝ) ≤ 5))
  link := r.link
  dial := r.dial
  read_length := r.read_fee _
  read_angles _ := .real _

end Ready
end Concert

end Head
end

open Ultra ZoomCalc Geo T.Glide Head

/-- Certificate of the phase recipe. -/
class Heads [Request] [Design] [Forecast] [Pen.Press] [Camera] [Flute] : Prop where
  receipt [Zoom] {m} {p : Concert m} : p.Ready → p.Receipt

namespace Head.Concert.Ready
export Heads (receipt)
end Head.Concert.Ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
