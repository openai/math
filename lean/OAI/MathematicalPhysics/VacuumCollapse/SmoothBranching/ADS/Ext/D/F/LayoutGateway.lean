module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutCircuit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveIngress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Core

/-!
# Emission layout

ADS `demit`, arrangement of the emitting stations. A "gateway" is
a station layout, with logistical, optical and clearance data.

* A `Kiosk` gives the stations and circuit. Each station has two blocks
  of primary glider modes. A carrier (*E*) can be paid on the wire or
  gate side; each such endpoint (`Target`) points to a port (`Tap`),
  which is one or both of the blocks at a station.
* The payments use transactions of short rays (*D*), each paying off
  a batch of gliders and carrier harmonics (emitter), or paying a
  tone internal to the glider station (detuner). This is set up in
  the `Foundry`, which knows the detuner rays but does not yet know
  the final glider chirps.
* Glider choice and emitter rays then complete the `Gateway`. Local
  geometry and arithmetic certificates usable from there are
  collected in `Gateway.Won`.

Locations and speeds are in pocket coordinates (depth x and pocket
angle Y); pitches and Deck conventions are as in `Wave.Ingress`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide J RoadRates
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

/-! ## Kiosk -/

namespace Chance
variable (c : Chance)

def singers : ℕ := c.m.v 232.5
instance : NeZero c.singers := ⟨(c.m.pos (by decide +kernel)).ne'⟩
abbrev bellWidth : ℝ := c.ω * (0.2 + κ)
abbrev banner : ℕ := c.m.v 241.30

/-- D frequency scale g^J. -/
abbrev brass : K := mon (-(c.ω * ADS.c 25))

abbrev circuitFee : ℝ := c.ω * 1e-19

end Chance

instance : Reps HalfBelt HalfBelt := .standard _
instance : StandardZ HalfBelt := .ofStandard _
instance : DiscreteZ HalfBelt := .standard
instance : Tabular HalfBelt := .finite

structure Kiosk where
  c : Chance
  outside : Choir
  Stop : Tablet
  circuit : Circuit outside.Voice Stop
  xSlot : Stop → K

namespace Kiosk
variable (k : Kiosk)

abbrev Glider := k.Stop × Fin 2 × Fin k.c.singers
abbrev Port := Tap k.Stop
abbrev Connector := k.circuit.Connector
/-- Internal carriers: a pair per connector. -/
abbrev Inside := k.Connector × Bool
abbrev Carrier := k.outside.Voice ⊕ k.Inside
/-- Endpoint of a carrier (external only on wire). -/
abbrev Target := k.outside.Voice ⊕ k.Inside × HalfBelt
abbrev Detuner := k.Stop × Fin (2 * k.c.singers)

abbrev center : K := mon (k.c.ω * 0.275)

abbrev Needles := k.Glider → Chirp

def side (s : k.Stop) : HalfBelt := if k.circuit.color s then .gate else .wire

def half : k.Target → HalfBelt
  | .inl _ => .wire
  | .inr (_, h) => h

def port : k.Target → k.Port
  | .inl i => k.circuit.src (.inl i)
  | .inr ((i, _), .wire) => k.circuit.src (.inr i)
  | .inr ((i, _), .gate) => k.circuit.dst i

def carrier : k.Target → k.Carrier
  | .inl i => .inl i
  | .inr (i, _) => .inr i

/-- The port as glider packet. Every primary in it is counted once. -/
def crew (p : k.Port) : Word k.Glider :=
  tap (fun (s, b) => ∑ i : Fin k.c.singers, Finsupp.single (s, b, i) 1) p

def toll : HalfBelt → k.Carrier → ℕ
  | .wire, .inl i => (k.crew (k.port (.inl i))).len
  | .gate, .inl _ => 0
  | h, .inr i => (k.crew (k.port (.inr (i, h)))).len

/-- Connector jump of a single glider rotation. -/
def jump (i : k.Connector) (j : k.Glider) : K :=
  k.crew (k.circuit.src (.inr i)) j - k.crew (k.circuit.dst i) j

/-- Glider rotation producing a unit connector jump. -/
def dual (i : k.Connector) (j : k.Glider) : K :=
  k.circuit.dual i (j.1, j.2.1) / k.c.singers

open Classical in
/-- Projection onto compatible rotations; second index runs through
Glider coordinates for each row. -/
def compat (j l : k.Glider) : K :=
  (if j = l then 1 else 0) - ∫ᶻ i, k.jump i j * k.dual i l ∂tabZ k.Connector

/-- External action by a unit of compatible rotation. -/
def axial (j : k.Glider) : K :=
  (k.crew (k.circuit.base, 1)).dot (k.compat j) / (k.c.G * k.c.mz)

/-- Internal test frequency in a detuner payment. -/
def signal (d : k.Detuner) (x : K) : K :=
  K.sqrt ((d.2 : ℕ) + 1) * (x - k.xSlot d.1) / (k.c.b.a * mon (k.c.ω * 0.5))

/-- Kiosk entry conditions for commissioning and for glider choice.
`H` is a standard lower bound on the two-block charge ratio. -/
structure Good (H : ℝ) : Prop where
  ok : k.circuit.Ok k.c.G (fun i => (k.outside.front i).freq / k.c.mz) H k.c.circuitFee
  lift_x : Lifts k.xSlot
  spread (s) : Price (k.c.ω * (0.4 - 1.02 * κ)) (k.xSlot s - k.center)
  gap (s) : Low (k.c.ω * (0.4 - κ)) (k.xSlot s - k.center)
  spacing {s t} : s ≠ t → Low (k.c.ω * (0.4 - κ)) (k.xSlot s - k.xSlot t)
  wire {s} : k.side s = .wire → k.center < k.xSlot s
  gate {s} : k.side s = .gate → k.xSlot s < k.center

/-- Glider data needed in designing D transactions. -/
structure Nails (n : k.Needles) : Prop where
  freq : Lifts fun i => (n i).freq
  tone : Lifts fun i => (n i).tone
  space : Lifts fun p : k.Glider × _ => (n p.1).space p.2
  mesh (i) : IntK ((n i).freq / k.c.mz)
  fine (i) : IntK ((n i).tone / k.c.y.time.fine)
  block (s b) :
    ∑ i : Fin k.c.singers, (n (s, b, i)).freq = k.c.mz * k.circuit.qty (s, b)
  coarse (s b) :
    IntK ((∑ i : Fin k.c.singers, (n (s, b, i)).tone) / k.c.y.time.coarse)
  pitch (i) : Price (-2 * k.c.ω) (n i).tone
  hol (i x y) : Price (0.01 * k.c.ω) x →
    Hol (n i).space (disc (0.02 * k.c.ω) (x, y))
  speed (i x y v) : Price (0.01 * k.c.ω) x → Price 0 v →
    Price (-2 * k.c.ω) (difZ (n i).space (x, y) v)
  deck (i z) : k.c.DeckY z → ∃ v, Turn v ∧
    ∀ x y, Price (0.01 * k.c.ω) x → (n i).space (x, y + z) = (n i).space (x, y) + v

end Kiosk

/-- The payee and Road registers. -/
structure Press extends Kiosk where
  Cell : Tablet
  aim : Cell → toKiosk.Target × Fin c.banner

namespace Press
variable (p : Press)

abbrev Emit := p.Cell × Bool
abbrev Txn := p.Detuner ⊕ p.Emit

abbrev register : Register where
  Glider := .of p.Glider
  Carrier := .of p.Carrier
  Txn := .of p.Txn
  legs := 2 * ADS.c 26
  three := by
    have h := p.c.m.one_lt (q := 26) (by decide)
    rw [p.c.m.agree (by decide)] at h
    omega

abbrev Leaf := p.register.Leaf
abbrev Leg := p.register.Legno

abbrev target (a : p.Cell) := (p.aim a).1
abbrev carrierAt (a : p.Cell) := p.carrier (p.target a)
abbrev portAt (a : p.Cell) := p.port (p.target a)
abbrev crewAt (a : p.Cell) := p.crew (p.portAt a)
abbrev times (a : p.Cell) : ℕ := (p.aim a).2 + 1

def pay : Payee p.register where
  coupon
    | .inl _ => 0
    | .inr (a, _) => .single (p.carrierAt a) (p.times a)
  coin
    | .inl _ => 0
    | .inr (a, _) => -(p.times a • p.crewAt a)
  internal
    | .inl _ => False
    | .inr _ => True

def stop : p.Txn → p.Stop
  | .inl a => a.1
  | .inr (a, _) => (p.portAt a).1

def whistle : p.Txn → K → K
  | .inl a => p.signal a
  | .inr _ => 0

end Press

/-! ## Wave data -/

/-- Data on a D ray: a short chirp on its tubes (stratified for
meeting algebra), with a parametrization for transport along
characteristics. -/
structure Arrow where
  chirp : Chirp
  tube : ℕ → K × K → Prop
  clock : K × K → K
  path : K × K → K → K × K
  rate : K × K → K
  badge : K × K → K

/-- The inventory, book-keeping and rays fixed before choosing
glider chirps.
* `hole`: common angular reference near detuners.
* `pip`: bump around `peak` in a connector aperture.
* `bell`: angular bump localizing a transaction.
* `shade`: launch bump.
* `fan`: prediction of angular cell coordinate based on launch x.
* `vel`, `weight`: single standard planar seed for all transactions;
  `size` scales momentum, velocity transforms as stretch(vel + shift).
-/
structure Foundry extends Press where
  key : StampKey toPress.register
  inside : toPress.Inside → Front
  hole : K
  peak : toPress.Inside → K
  pip : toPress.Inside → K → K
  seat : toPress.Txn → K
  bell : toPress.Txn → K → K
  shade : toPress.Leaf → K → K
  fan : toPress.Leaf → K → K
  vel : toPress.Leg → ℝ
  weight : toPress.Leg → ℝ
  size : toPress.Txn → K
  stretch : toPress.Txn → K
  shift : toPress.Txn → K
  start : toPress.Leaf → K
  first : toPress.Detuner → toPress.Leg → Arrow

def Foundry.meet (f : Foundry) (τ : f.Txn) : K × K :=
  (f.xSlot (f.stop τ), f.seat τ)

def Foundry.front (f : Foundry) : f.Carrier → Front :=
  Sum.elim f.outside.front f.inside

/-- Completed layout with glider chirps and emitters. -/
structure Gateway extends Foundry where
  g : toFoundry.Needles
  more : toFoundry.Emit → toFoundry.Leg → Arrow

namespace Gateway
variable (f : Gateway)

def arrow (l : f.Leaf) : Arrow := Sum.elim f.first f.more l.1 l.2

abbrev road : Road where
  c := f.c
  r := f.register
  pay := f.pay
  key := f.key
  Stop := f.Stop
  center := f.center
  xSlot := f.xSlot
  home i := i.1
  d l := (f.arrow l).chirp
  e := f.front
  g := f.g
  start := f.start
  tube l := (f.arrow l).tube
  toll := f.toll

end Gateway

/-! ## D rays -/

def Chirp.momentum (p : Chirp) (c : Chance) (u : KV 4) : KV 4 :=
  fun i => difZ (p.phase c 0) u (Pi.single i 1)

def Road.cellXY (r : Road) (w : GaugeWidth) (q : K × K) : Set (K × K) :=
  disc (r.c.normalWidth r.center w q.1) q.1 ×ˢ disc (r.c.yWidth r.center q.1) q.2

def tailXY (u : KV 4) : K × K := (u 2, u 3)

namespace Arrow

variable (a : Arrow)

def foot (q : K × K) : K := (a.path q 0).1

/-- Follow this ray backwards/forwards from its start, until reaching
the indicated fraction (in clock time). -/
def move (q : K × K) (t : K) : K × K := a.path q (t * a.clock q)

/-- Clock interval up to here, slightly enlarged. -/
def interval (c : Chance) (q : K × K) : Set K :=
  {v | ∃ t ∈ Set.Icc (0 : K) 1, Price c.ω (v - t * a.clock q)}

variable (c : Chance)

def p (u : KV 4) : KV 4 := (a.chirp.tempo c)⁻¹ • a.chirp.momentum c u
def v (u : KV 4) : KV 4 := (c.b.gPocket u)⁻¹ *ᵥ a.p c u

structure Pilot (u : KV 4) : Prop where
  null : a.p c u ⬝ᵥ a.v c u = 0
  heading : Price (0.13 * c.ω) (a.p c u - Geo.heading (c.b.gPocket u) true 0)
  hess (e) : Price 0 e → Price (-0.02 * c.ω) (difZ (a.p c) u e)
  speed : 0.9 < a.v c u 3

variable (r : Road) (n : ℕ) (start : K)

/-- The clock law through a tube point q, at any point of its
trajectory back to launch. -/
structure PathLaw (q : K × K) (v : K) : Prop where
  tube : a.tube n (a.path q v)
  bed : r.c.Bed q.1 → r.c.Bed (a.path q v).1
  front : r.c.FrontRow q.1 → r.c.FrontRow (a.path q v).1
  active : Chance.fog (r.center / 2) q.1 → Chance.fog (r.center / 2) (a.path q v).1
  travel : Price (0.134 * r.c.ω) ((a.path q v).2 - q.2)
  clock : a.clock (a.path q v) = v
  flow {t} : t ∈ Set.Icc (0 : K) 1 → a.move (a.path q v) t = a.path q (t * v)
  hol : Hol (a.path q) (disc r.c.ω v)

structure Stable (q : K × K) (w : GaugeWidth) : Prop where
  tube : r.cellXY w q ⊆ {z | a.tube n z}
  space : Hol a.chirp.space (r.cellXY w q)
  clock : Hol a.clock (r.cellXY w q)
  rate : Hol a.rate (r.cellXY w q)
  hol {t} : t ∈ Set.Icc (0 : K) 1 → Hol (a.move · t) (r.cellXY w q)
  maps {t} : t ∈ Set.Icc (0 : K) 1 →
    Set.MapsTo (a.move · t) (r.cellXY w q) (r.cellXY w (a.move q t))

structure ReadyAt (q : K × K) : Prop where
  ap : r.c.d.Ap r.c.b 520 q.2
  depth : Price (0.270 * r.c.ω) q.1
  top : q.1 < 0.01 * r.c.bedTop
  badge : a.badge q = 1
  price_clock : Price (0.269 * r.c.ω) (a.clock q)
  price_rate : Price (-0.2 * r.c.ω) (a.rate q)
  rate_ne : a.rate q ≠ 0
  pilot (u) : tailXY u = q → a.Pilot r.c u
  stable (w) : a.Stable r n q w
  path {v} : v ∈ a.interval r.c q → a.PathLaw r n q v
  endpt : a.path q (a.clock q) = q
  velocity (u) : tailXY u = q →
    difZ (a.path q) (a.clock q) 1 = a.rate q • tailXY (a.v r.c u)
  launch : r.c.DeckY ((a.path q 0).2 - start)
  turn : ¬ r.c.Transverse r.center (a.foot q)
  start : r.c.DeckY (q.2 - start) → a.clock q = 0
  tube_deck {y} : r.c.DeckY y → a.tube n (q + (0, y))
  clock_deck {y} : r.c.DeckY y → a.clock (q + (0, y)) = a.clock q
  rate_deck {y} : r.c.DeckY y → a.rate (q + (0, y)) = a.rate q
  move_deck {y t} : r.c.DeckY y → t ∈ Set.Icc (0 : K) 1 →
    a.move (q + (0, y)) t = a.move q t + (0, y)

/-- On the support of a badge (needed only through the bed), steps
back to launch cannot enter a tube from outside it. -/
structure Marginal (q : K × K) : Prop where
  path {t} : t ∈ Set.Icc (0 : K) 1 → a.tube n (a.move q t) → a.tube n q
  launch : a.tube n (a.foot q, start) → a.tube n q

structure Ready : Prop where
  freq : a.chirp.freq = 0
  tone : IntK (a.chirp.tone / r.c.y.time.coarse)
  tempo : ExactPrice 0 (a.chirp.tempo r.c / r.c.brass)
  deck {y} : r.c.DeckY y → ∀ q, a.chirp.space (q + (0, y)) = a.chirp.space q
  here {n q} : n ≤ r.c.wall → a.tube n q → a.ReadyAt r n start q
  marginal {n q} : n ≤ r.c.wall → r.c.Bed q.1 → a.badge q ≠ 0 →
    a.Marginal n start q

end Arrow

/-! ## Payments -/

namespace Gateway
variable (f : Gateway)

/-- All leaves of the transaction at the same point; no
temporal condition required here. -/
def Cross (τ : f.Txn) (q : K × K) : Prop :=
  ∀ i : f.Leg, (f.arrow (τ, i)).tube f.c.wall q

/-- Ripple in the payment identity:
  Σ φ_leg = φ_coupon + φ_coin + whistle + ripple. -/
def ripple (τ : f.Txn) (q : K × K) : K :=
  -f.road.space (f.pay.change τ) q - f.whistle τ q.1

/-- Components in the null frame of leg momentum divided by
D frequency scale. Columns 1, 2, 3 are longitudinal, axial,
meridian-screen components. -/
def leg (τ : f.Txn) (u : KV 4) (i : f.Leg) : KV 4 :=
  f.c.brass⁻¹ •
    ((Geo.frame (f.c.b.gPocket u) true)ᵀ *ᵥ (f.arrow (τ, i)).chirp.momentum f.c u)

/-- Leg close to planar template. -/
structure PlanarAt (τ : f.Txn) (u : KV 4) (i : f.Leg) : Prop where
  longitudinal : Price (0.18 * f.c.ω)
    (f.leg τ u i 1 - f.size τ * K.real (f.weight i))
  axial : f.leg τ u i 2 = 0
  slope : Price (2 * κ * f.c.ω)
    (f.leg τ u i 3 / f.leg τ u i 1 / f.c.dSlope -
      f.stretch τ * (K.real (f.vel i) + f.shift τ))

def Precise (τ : f.Txn) (x : K) : Prop :=
  Price (0.45 * f.c.ω) (x - f.xSlot (f.stop τ))

structure Exchange (τ : f.Txn) (q : K × K) : Prop where
  seat : ∃ y, f.c.DeckY y ∧ Price f.c.bellWidth (q.2 - f.seat τ - y)
  radial : Price f.c.beamWidth (q.1 - f.xSlot (f.stop τ))
  planar (u) : tailXY u = q → ∀ i, f.PlanarAt τ u i
  /-- Ripple modulo a deck index. A single correction on the whole
  probe cell (also at glow widths). -/
  small (w) : ∃ k : K, Turn k ∧
    ∀ z ∈ f.road.cellXY w q, Price (10 * f.c.ω) (f.ripple τ z - k)
  hol (w) : Hol (f.ripple τ) (f.road.cellXY w q)
  fan : f.Precise τ q.1 → ∀ i, ∃ y, f.c.DeckY y ∧
    Price (f.c.yCore + 1.9 * κ * f.c.ω) (q.2 - f.fan (τ, i) ((f.arrow (τ, i)).foot q) - y)

end Gateway

namespace Foundry
variable (f : Foundry)

structure Banners : Prop where
  hol (τ y) : Hol (f.bell τ) (disc f.c.yCore y)
  price (τ y) : Price 0 (f.bell τ y)
  deck {z} : f.c.DeckY z → ∀ τ y, f.bell τ (y + z) = f.bell τ y
  seat {τ y} : f.bell τ y ≠ 0 → ∃ z, f.c.DeckY z ∧ Price f.c.bellWidth (y - f.seat τ - z)
  twin (a) : f.bell (.inr (a, true)) = f.bell (.inr (a, false))
  cover (i n t y) : (f.front (f.carrier i)).Outer f.c (t, y) →
    ∃ s : Finset f.Cell,
      (∀ a, a ∈ s ↔ f.aim a = (i, n) ∧ f.bell (.inr (a, true)) y ≠ 0) ∧
      ∑ a ∈ s, f.bell (.inr (a, true)) y = 1
  cluster (a) : Price (0.12 * f.c.ω) (f.seat (.inl a) - f.hole)
  weight (a) :
    ExactPrice f.c.bellWidth (∫ᶻ y in (0 : K)..f.c.b.a * (2 * K.pi), f.bell (.inl a) y)

structure Shades : Prop where
  start (l) : Price (0.19 * f.c.ω) (f.start l - f.seat l.1)
  shade (l x) : Price 0 (f.shade l x)
  hol (l x) : Hol (f.shade l) (disc f.c.loWidth x)
  fan (l x) : Hol (f.fan l) (disc f.c.loWidth x)
  maps (l x) : Set.MapsTo (f.fan l) (disc f.c.loWidth x)
    (disc f.c.yCore (f.fan l x))
  seat {l x} : f.shade l x ≠ 0 → Price f.c.bellWidth (f.fan l x - f.seat l.1)

structure Seed : Prop where
  physical : Gen.Physical f.vel f.weight
    {c | ∀ i, (c i).natAbs ≤ f.c.m.v 241.49}
  cubic : ∑ i, f.weight i * f.vel i ^ 3 ≠ 0
  size (τ) : ExactPrice 0 (f.size τ)
  stretch (τ) : ExactPrice 0 (f.stretch τ)
  shift (τ) : Price 0 (f.shift τ)
  twins (a) : f.seat (.inr (a, true)) = f.seat (.inr (a, false)) ∧
    f.stretch (.inr (a, true)) = f.stretch (.inr (a, false)) ∧
    Low 0 (f.shift (.inr (a, true)) - f.shift (.inr (a, false)))

structure Pins : Prop where
  inner {i y} : f.pip i y ≠ 0 → ∀ t, (f.inside i).Inner f.c (t, y)
  peak (i) : f.peak i ∈ Set.Icc 0 (f.c.b.a * (2 * K.pi))
  plateau {i y} : Price (1e-12 * f.c.ω) (y - f.peak i) → f.pip i y = 1
  bound (i y) : f.pip i y ∈ Set.Icc 0 1
  hol (i y) : Hol (f.pip i) (disc (1e-12 * f.c.ω) y)
  deck {z} : f.c.DeckY z → ∀ i y, f.pip i (y + z) = f.pip i y
  orientation (i u) : (f.inside i).Footprint f.c (tailXY u) →
    0 < (if i.2 then -1 else (1 : K)) * (f.inside i).vector f.c u 2
  freq (i) : (f.front (f.carrier i)).freq = f.c.mz * tap f.circuit.qty (f.port i)

structure Portable : Prop where
  aim : Lifts f.aim
  peak : Lifts f.peak
  pip : Lifts (Function.uncurry f.pip)
  seat : Lifts f.seat
  bell : Lifts (Function.uncurry f.bell)
  shade : Lifts (Function.uncurry f.shade)
  fan : Lifts (Function.uncurry f.fan)
  size : Lifts f.size
  stretch : Lifts f.stretch
  shift : Lifts f.shift
  start : Lifts f.start

end Foundry

/-! ## Clearance and layout contract -/

namespace Gateway
variable (f : Gateway)

structure Portable : Prop where
  tone : Lifts fun l => (f.arrow l).chirp.tone
  space : Lifts fun z : f.Leaf × _ => (f.arrow z.1).chirp.space z.2
  clock : Lifts fun z : f.Leaf × _ => (f.arrow z.1).clock z.2
  path : Lifts fun z : f.Leaf × (K × K) × K => (f.arrow z.1).path z.2.1 z.2.2
  rate : Lifts fun z : f.Leaf × _ => (f.arrow z.1).rate z.2
  badge : Lifts fun z : f.Leaf × _ => (f.arrow z.1).badge z.2

def energy (w : Word f.Leaf) : K :=
  w.dot fun l => (f.arrow l).chirp.tempo f.c / f.c.brass

def interval (u : KV 4) (w : Word f.Leaf) : K :=
  let p := w.dot (fun l => f.c.brass⁻¹ • (f.arrow l).chirp.momentum f.c u)
  p ⬝ᵥ ((f.c.b.gPocket u)⁻¹ *ᵥ p)

/-- Clearance test through the footprint. -/
def Clear : Prop :=
  ∀ (u : KV 4) (t : K) (ℓ : f.register.Label),
    ℓ.D ≠ 0 → ℓ.Clear → ℓ.D.len ≤ f.c.m.v 241.49 →
    (∀ l, ℓ.D l ≠ 0 → (f.arrow l).tube f.c.wall (tailXY u) ∧ f.road.Heard l.1 t (u 3)) →
    Low (0.075 * f.c.ω) (f.energy ℓ.D) ∧
      ((∃ l n, ℓ.D = Finsupp.single l n) ∨ Low (0.402 * f.c.ω) (f.interval u ℓ.D))

/-- Commissioned layout. -/
structure Won : Prop where
  good : f.Good 0
  nails : f.Nails f.g
  orchestra : f.road.orchestra.Sound f.c
  keyed : f.road.Keyed
  pay : f.pay.Portable
  bound : f.pay.Bounded (f.c.m.v 241.31)
  tone : f.road.toneS.Balanced f.pay
  braided (t x y) : f.road.Braided f.c.wall t x y
  sparse (t x y) {n} : n ≤ f.c.wall → f.road.Sparse n t x y
  portable : f.toFoundry.Portable
  travel : f.Portable
  banners : f.Banners
  shades : f.Shades
  seed : f.Seed
  pins : f.Pins
  rays (l) : (f.arrow l).Ready f.road (f.start l)
  exchange {τ q} : f.Cross τ q → f.Exchange τ q
  entry {l x} : f.shade l x ≠ 0 → f.c.Bed x ∧ (f.arrow l).tube 1 (x, f.start l)
  back {τ q} : f.Precise τ q.1 → f.bell τ q.2 ≠ 0 →
    ∀ i, (f.arrow (τ, i)).tube 1 q ∧ f.shade (τ, i) ((f.arrow (τ, i)).foot q) = 1
  seat_cross (τ) : f.Cross τ (f.meet τ)
  seat_flag (a b) : (f.front (f.carrierAt a)).flag (f.seat (.inr (a, b))) ≠ 0
  clear : f.Clear

end Gateway

/-- Eligibility to receive glider choices. -/
def Foundry.Commissions (f : Foundry) : Prop :=
  ∀ g, f.Nails g → ∃ more, Gateway.Won ⟨f, g, more⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
