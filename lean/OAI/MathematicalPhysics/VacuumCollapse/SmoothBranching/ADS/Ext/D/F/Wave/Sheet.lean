module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveBench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorDFWaveEDSlate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Rail

/-!
# Inspection of a wave run on the acting slab

Fixing the control, these are data from the emission series visible to
the return solve. We unfold coefficients on the pocket cylinder, and
display glider and E-wave seals. On the acting slab the equations are
dressed as follows:

* A through-bench band of the source prescribes the corresponding band
  of the metric increment and any seals (as well as any launch).
* In clean degrees, the source has the bare nonlinear expansion about
  the pocket background, up to an issue supported in external tags.
* In determinant-background degrees, the fields detune; they are made
  before specifying the last glider layout.

Mirrors the sector and charge bookkeeping for the emission measurement
and clean leading terms of ADS (demit).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast] [Zoom]

open Fees

variable (f : Gateway)

/-- The fields inspected on through-slab and the corresponding seals. -/
structure Sheet (σ : Type) where
  slate : ED.Slate f.road
  y : Index f.c σ → Cyl → KM
  S : Index f.c σ → Cyl → KM
  bg : Index f.c σ → Cyl → KM
  issue : Index f.c σ → Cyl → KM
  tail : Index f.c σ → f.Glider → K → KC
  knot : Index f.c σ → HalfBelt → f.Carrier → ℤ → Slice → Screen

def lin (Λp : KC) : Glider.Operator f :=
  fun ℓ => f.c.lin Λp (f.road.momentum ℓ)

open scoped ComplexConjugate in
structure Prepped (Λp : KC) (q : Glider.Book f) : Prop where
  usable : f.Usable
  benched : f.Benched
  real : conj Λp = Λp
  price : Price 0 Λp
  ok : q.OK (lin f Λp)

variable {f} {σ : Type}

def Ambient {c : Chance} (t : Token c) : Prop :=
  t = .stat ∨ ∃ n, t = .income n

def earnings (f : Gateway) : ℝ := f.c.f * ADS.c 194
def slotFee (f : Gateway) : ℝ := 100 * f.c.ω
def minimum (f : Gateway) : ℝ := f.c.f * f.c.m.v 221

namespace Sheet

variable (s : Sheet f σ)

abbrev M (d : Index f.c σ) : Cyl → KM := s.bg d + s.y d
abbrev sl (d : Index f.c σ) (ℓ : f.register.Label) : Place → KM :=
  f.road.band ℓ (s.S d)
abbrev yl (d : Index f.c σ) (ℓ : f.register.Label) : Place → KM :=
  f.road.band ℓ (s.y d)
def gli (d : Index f.c σ) (ℓ : f.register.Label) : Place → KM :=
  f.bench.indicator (s.sl d ℓ)
def jets (z : Cyl) : Series (Token f.c ⊕ σ) Bare.Jet :=
  ⟨fun d => f.c.jet (s.M d) z⟩

variable [Finite σ]

structure RowVoice (f : Gateway) (d : Index f.c σ) (u : Cyl → KM) : Prop where
  tunes : f.Tunes (payload d) u
  detunes : Det d → f.Detunes (payload d) u
  symm {z} : z ∈ f.onBench → (u z).IsSymm
  pay {ℓ p} : f.road.Tickets ℓ → p ∈ f.bench → f.road.band ℓ u p ≠ 0 →
    f.road.Pays (letters d) (load d) (traces d) ℓ p.2.1

/-- Ambient fields are financed independently, with margin; they don't
launch legs or gliders. -/
structure Income (f : Gateway) (d : Index f.c σ) (u : Cyl → KM) : Prop where
  tunes : f.Tunes (payload d) u
  price : d ≠ 0 → ∀ z ∈ f.onBench, Price (sharp d + earnings f) (u z)
  source {z} : z ∈ f.onBench → u z ≠ 0 → Uses Ambient d
  origin {ℓ p} : f.road.Tickets ℓ → p ∈ f.bench → f.road.band ℓ u p ≠ 0 →
    Uses Ambient d ∧ ℓ.D = 0 ∧ (Uses (· = .stat) d → ℓ = 0)

open scoped ComplexConjugate

structure Clear (Λp : KC) (d : Index f.c σ) : Prop where
  bg : Income f d (s.bg d)
  issue : Income f d (s.issue d)
  equation : d ≠ 0 → ∀ z ∈ f.onBench,
    s.S d z = Bare.nonlin Λp (f.c.volume z.2.2) (s.jets z) d + s.issue d z
  bg_real {z} : z ∈ f.onBench → ∀ i j, conj (s.bg d z i j) = s.bg d z i j
  y_real {z} : z ∈ f.onBench → ∀ i j, conj (s.y d z i j) = s.y d z i j
  S_real {z} : z ∈ f.onBench → ∀ i j, conj (s.S d z i j) = s.S d z i j
  knot (h i n) : s.knot d h i (-n) = star (s.knot d h i n)

structure Address (f : Gateway) (d : Index f.c σ)
    (h : HalfBelt) (i : f.Carrier) (n : ℤ) : Prop where
  nonzero : n ≠ 0
  allowed : f.pay.Allowed (payload d) (.note i n)
  letters : n.natAbs ≤ Fees.letters d
  load : f.toll h i * n.natAbs ≤ Fees.load d
  internal : h = .gate → f.pay.internal i

structure Seals (d : Index f.c σ) : Prop where
  tail (j) : Glider.Beats f.c (s.tail d j)
  knot (h i n) : f.road.TraceAt i (s.knot d h i n)
  lift_tail : Lifts (Function.uncurry (s.tail d))
  lift_knot :
    Lifts fun z : _ × _ × _ × _ => s.knot d z.1 z.2.1 z.2.2.1 z.2.2.2
  address {h i n} : s.knot d h i n ≠ 0 → Address f d h i n
  load {j} : s.tail d j ≠ 0 → 1 ≤ Fees.load d ∧
    f.pay.Allowed (payload d) (.primary j 1)

/-- The band and any seals associated to the label fit this price. -/
structure Earns (d : Index f.c σ) (ℓ : f.register.Label) (p : ℝ) : Prop where
  yl : ∀ z ∈ f.bench, Price p (s.yl d ℓ z)
  tail {j} : ℓ = .primary j 1 → Price p (s.tail d j)
  knot {i n} : ℓ = .note i n → ∀ h, Price p (s.knot d h i n)
structure Glide (q : Glider.Book f) (a : Rail f)
    (d : Index f.c σ) (ℓ : f.register.Label) : Prop where
  ask : Glider.Ask f (payload d) ℓ (s.gli d ℓ) (a.gl d ℓ)
  get : Set.EqOn (s.yl d ℓ) (q.get false ℓ (s.gli d ℓ, a.gl d ℓ)) f.bench
  tail {j} : ℓ = .primary j 1 → s.tail d j = q.ring ℓ (s.gli d ℓ, a.gl d ℓ)

/-- Rough entry price, later also at full bill. -/
structure Pay (d : Index f.c σ) (p : ℝ) : Prop where
  y : ∀ z ∈ f.onBench, Price p (s.y d z)
  S : ∀ z ∈ f.onBench, Price p (s.S d z)
  bg : d ≠ 0 → ∀ z ∈ f.onBench, Price p (s.bg d z)
  tail : Price p (s.tail d)
  knot : Price p (s.knot d)

/-- Det agreement after reloading the layout. -/
structure AccordDet (cap : ℕ) {g e} (s' : Sheet (f.reload g e) σ) : Prop where
  y {d} : d.size ≤ cap → Det d → Set.EqOn (s.y d) (s'.y d) f.onBench
  bg {d} : d.size ≤ cap → Det d → Set.EqOn (s.bg d) (s'.bg d) f.onBench

structure TicketED (a : Rail f) (d : Index f.c σ)
    (ℓ : f.register.Label) (b : ED.Lane) : Prop where
  input : ED.Input f.road ℓ f.c.wall b (a.ed d ℓ)
  source : Set.EqOn (s.sl d ℓ) b f.bench
  get : Set.EqOn (s.yl d ℓ) (s.slate.h ℓ b (a.ed d ℓ)) f.bench
  knot {i n} : ℓ = .note i n →
    ∀ h, s.knot d h i n = s.slate.z ℓ b (a.ed d ℓ) h

structure Slot (Λp : KC) (q : Glider.Book f) (a : Rail f)
    (d : Index f.c σ) (ℓ : f.register.Label) : Prop where
  ed : ℓ.Hard → ∃ b, s.TicketED a d ℓ b
  driven : ℓ.D ≠ 0 → ED.Driven f.road ℓ Λp (s.yl d ℓ) (s.sl d ℓ)
  launch {l n z} : (n : ℤ) ≠ 0 → ℓ = .beam l n → z ∈ f.bench →
    f.c.DeckY (z.2.2 - f.start l) →
    ED.readD f.c (s.yl d ℓ) z = a.ed d ℓ (z.1, z.2.1)
  glide : ℓ.Gliding → s.Glide q a d ℓ
  price {p} : (∀ z ∈ f.bench, Price p (s.sl d ℓ z)) →
    Price p (a.ed d ℓ) → Price p (a.gl d ℓ) →
    s.Earns d ℓ (p - slotFee f)

structure Row (Λp : KC) (q : Glider.Book f) (a : Rail f)
    (d : Index f.c σ) : Prop where
  size : 2 * payload d ≤ f.c.wall
  bg : RowVoice f d (s.bg d)
  y : RowVoice f d (s.y d)
  S : RowVoice f d (s.S d)
  seals : s.Seals d
  pay : s.Pay d (minimum f)
  slot {ℓ} : f.road.Tickets ℓ → s.Slot Λp q a d ℓ
  clear : Clean d → s.Clear Λp d

structure Ready (cap : ℕ) (Λp : KC) (q : Glider.Book f) (a : Rail f) : Prop where
  prepped : Prepped f Λp q
  funded : a.Funded
  slate : s.slate.Ready Λp
  cap_pos : 0 < cap
  row {d} : d.size ≤ cap → s.Row Λp q a d
  y_zero : s.y 0 = 0
  S_zero : s.S 0 = 0
  head {z} : z ∈ f.onBench → s.bg 0 z = f.c.met z.2.2
  spot {z} : z ∈ f.onBench → s.jets z 0 = f.c.spot z.2.2

/-- Earned at full price. -/
def Paid (cap : ℕ) (z : Year) (txn : Set σ) : Prop :=
  ∀ d, d.size ≤ cap → s.Pay d (Fees.bill z txn d)

/-- Through-cap total seals, exactly as inspected for release. -/
def tails (cap : ℕ) : f.Glider → K → KC :=
  ∑ d ∈ MI.cap cap, s.tail d

def knots (cap : ℕ) : HalfBelt → f.Carrier → ℤ → Slice → Screen :=
  ∑ d ∈ MI.cap cap, s.knot d

def Earn (cap : ℕ) (p : ℝ) : Prop :=
  Price p (s.tails cap) ∧ Price p (s.knots cap)

variable {s} {Λp : KC} {q : Glider.Book f} {a : Rail f}
  {d : Index f.c σ} {ℓ : f.register.Label}

structure Silent (s : Sheet f σ) (d : Index f.c σ) (ℓ : f.register.Label) : Prop where
  yl : Set.EqOn (s.yl d ℓ) 0 f.bench
  tail {j} : ℓ = .primary j 1 → s.tail d j = 0
  knot {i n} : ℓ = .note i n → ∀ h, s.knot d h i n = 0

theorem Slot.silent (h : s.Slot Λp q a d ℓ) (hS : Set.EqOn (s.sl d ℓ) 0 f.bench)
    (he : a.ed d ℓ = 0) (hg : a.gl d ℓ = 0) : s.Silent d ℓ := by
  have hp (p) : s.Earns d ℓ p := by
    have w := h.price (p := p + slotFee f)
      (fun z hz => by rw [hS hz]; exact .zero)
      (he ▸ Price.zero) (hg ▸ Price.zero)
    rwa [add_sub_cancel_right] at w
  exact ⟨fun z hz => zero_of_price (fun p => (hp p).yl z hz),
    fun e => zero_of_price (fun p => (hp p).tail e),
    fun e b => zero_of_price (fun p => (hp p).knot e b)⟩

theorem Row.wall (h : s.Row Λp q a d) : payload d ≤ f.c.wall :=
  le_trans (by omega) h.size

theorem Row.tunes (h : s.Row Λp q a d) :
    f.Tunes (payload d) (s.M d) :=
  h.bg.tunes.add h.y.tunes

theorem Row.detunes (h : s.Row Λp q a d) (hd : Det d) :
    f.Detunes (payload d) (s.M d) :=
  (h.bg.detunes hd).add (h.y.detunes hd)

omit [Finite σ] in
theorem Pay.M {p} (hp : s.Pay d p) (hd : d ≠ 0) (z) (hz : z ∈ f.onBench) :
    Price p (s.M d z) := (hp.bg hd z hz).add (hp.y z hz)

theorem AccordDet.M {cap} {g e} {s' : Sheet (f.reload g e) σ} (h : s.AccordDet cap s')
    (hd : d.size ≤ cap) (ht : Det d) : Set.EqOn (s.M d) (s'.M d) f.onBench :=
  fun _ hz => congrArg₂ (· + ·) (h.bg hd ht hz) (h.y hd ht hz)

section
variable [FourierTheory]

theorem Pay.yl {p} (hp : s.Pay d p) (h : s.Row Λp q a d) (ℓ z) (hz : z ∈ f.bench) :
    Price p (s.yl d ℓ z) :=
  h.y.tunes.wheels.band_price hz (fun _ _ => hp.y _ hz)

theorem Pay.sl {p} (hp : s.Pay d p) (h : s.Row Λp q a d) (ℓ z) (hz : z ∈ f.bench) :
    Price p (s.sl d ℓ z) :=
  h.S.tunes.wheels.band_price hz (fun _ _ => hp.S _ hz)
end

end Sheet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave
