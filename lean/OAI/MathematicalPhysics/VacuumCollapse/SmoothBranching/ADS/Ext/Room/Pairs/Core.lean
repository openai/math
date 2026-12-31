module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Pier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Two.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field

/-!
# Two-moment steering from a winding launch

See ADS `rell`, radial and angular moments,
and booking the preliminary axisymmetric load. We use a congruence
launched at closest angular approach with zero leading radial slope.
It winds in the radial launch label.

* Geometric input: `Vega`, the central ray chart and its decoding map
  in a polar cap. Approximation requirements are phrased in *decode*
  variables. `Ready` is its relation to a pen.
* `heat` is the ideal density made with an auxiliary program (voice).
  `Theory` makes a toric reservation, a family of programs, and offers
  incremental steering of the moment pair, all independent of the pen.
* `Offer` and `Met` are also used in passing from this ideal load to the
  actual effective equation.

See `Two` on the cylinder moment problem. Here and there we use density
normalizations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Cal Polaris
open scoped Matrix

local infix:50 " ≤ₛ " => LEstd

section
variable [Zoom]

abbrev Layer := KV 4 → KMat 4 4
abbrev Voice := Bool → KV 4 → K

/-! ## Regions -/

variable (P : Pier)

/-- Unoriented box spanning both poles. -/
def band : Set (KV 4) :=
  {x | |P.R x - rp| ≤ₛ 0.18 * P.ep ∧ u x ≤ₛ 0.66 * P.p}

/-- Where conservation or ruling tests can fail. -/
def tip : Set (KV 4) :=
  {x ∈ band P | 0.644 * P.p ≤ₛ u x}

def cap (b : Bool) : Set (KV 4) :=
  {x ∈ band P | 0 ≤ isom b x 3}

/-- Support bound on the reservation. -/
def strip : Set (KV 4) :=
  {x | |P.R x - rp| ≤ 0.16 * P.ep ∧ u x ≤ 0.659 * P.p}

def disk : Set (KV 2) := Two.disk (0.27 * P.p)

/-! ## The cap chart -/

/-- Region for the decoding approximation.
`y = (τ,q,T)` uses a hybrid radial coordinate T (launch radius in
rescaled units) at t/√27 equal to τ, with reversal for the second cap. -/
def test : Set (KV 4) :=
  {y | q y ∈ Two.disk (0.28 * P.p) ∧ |y 3 - rp| ≤ 0.14 * P.ep}

/-- Launch geometry for polar steering.

`Q` is the winding rate with respect to rescaled launch radius;
`c` is the trapped radius in leading variables as a function of the
signed impact. `pos` is the core chart; the labels use rescaled radius
while the chart itself uses actual thin launch width in that slot. -/
structure Vega (P : Pier) where
  Q : K
  c : K → K
  pos : Bool → KV 4 → KV 4
  label : Bool → KV 4 → KV 4

def unpack (v : KV 4) : DSL.Coord K := ((fun i => v i.castSucc), v 3)

end

section
variable [Zoom] {P : Pier}

namespace Vega
variable (V : Vega P)

/-- Illuminated window. -/
def win (b : Bool) : Set (KV 4) :=
  {x ∈ cap P b | |V.label b x 2| ≤ₛ 0.32 * P.p}

def addr (b : Bool) (x : KV 4) : KV 4 :=
  let v := V.label b x
  vec4 (v 0) (P.s * v 1) (v 2) (v 3)

def seat (b : Bool) (x : KV 4) : DSL.Coord K :=
  unpack (V.addr b x)

/-- Elementary transported beam: scale set at launch. -/
def ray (b : Bool) (x : KV 4) : KMat 4 4 :=
  let j := Jac (V.pos b) (V.addr b x)
  |j.det|⁻¹ • Matrix.vecMulVec (j.col 3) (j.col 3)

def turn (T : K) : K := V.Q * (T - rp)

/-- Leading radial prediction (with flat launch). -/
def rad (z : KV 2) (T : K) : K :=
  let θ := V.turn T
  let c := V.c (Two.impact z θ)
  c + (T - c) * Two.cosh (Two.length z θ)

def point (b : Bool) (y : KV 4) : KV 4 :=
  P.here b (y 0) (q y) (V.rad (q y) (y 3))

/-- Prediction of the rescaled labels there. -/
def predict (y : KV 4) : KV 4 :=
  let θ := V.turn (y 3)
  let s := Two.length (q y) θ
  vec4 (K.sqrt 27 * (y 0 - s)) (y 3) (Two.impact (q y) θ) (K.sqrt 3 * s)

/-- Geometry requirements for the profile construction.
`w` is the width fee, `d` is the model precision. -/
structure Good (g : Layer) (w d : ℝ) : Prop where
  Q_price : Price 0 V.Q
  Q_min : 2000 ≤ V.Q * P.ep
  pitch : Two.Regular 0 0 V.c
  light (b) : LiftsOn (V.label b) (cap P b)
  wide {b x} : x ∈ cap P b → Hol (V.label b) (P.box w x)
  stable {b x y a} : a = w ∨ a = P.T → x ∈ cap P b → y ∈ P.box a x →
    High a (V.label b y - V.label b x)
  shift {b x} : x ∈ cap P b → ∀ t,
    V.label b (AxK.shiftT t x) = AxK.shiftT (Polaris.sign b * t) (V.label b x)
  near {b x} : x ∈ cap P b → |P.R x - V.label b x 1| ≤ 0.01 * P.ep
  beam (b) : LiftsOn (V.ray b) (V.win b)
  arc {b x} : x ∈ V.win b → Hol (V.ray b) (P.box w x)
  cost {b x} : x ∈ V.win b → Price 0 (V.ray b x)
  time {b x} : x ∈ V.win b → AxK.StationaryAt (V.ray b) x
  chart {b x} : x ∈ V.win b → EE.Spot.IsChartAt (V.pos b) (V.addr b x)
  forward {b x} : x ∈ V.win b → V.pos b (V.addr b x) = x
  back {b x} : x ∈ V.win b → ∀ᶠ a in hood (V.addr b x), V.addr b (V.pos b a) = a
  ruled {b x} : x ∈ V.win b →
    ∀ i, EE.Spot.christ (EE.Spot.pull (V.pos b) g) (V.addr b x) i 3 3 = 0
  mono {y} : y ∈ test P → 0 < difZ (V.rad (q y)) (y 3) 1
  radius {y} : y ∈ test P → |V.rad (q y) (y 3) - y 3| ≤ 0.01 * P.ep
  fits (b) {y} : y ∈ test P → V.point b y ∈ V.win b
  target (b) {y} : y ∈ test P → Price d (V.label b (V.point b y) - V.predict y)

/-- Relation to the pen carrying the auxiliary waves. -/
structure Ready (stave : Stave K) : Prop where
  tiled : stave.tiled = true
  pos (b a) : V.pos b a = (stave.wing b).chart.pos (unpack a)
  shine {b x} : x ∈ V.win b → (stave.wing b).shine (V.seat b x).1 = 1
  canvas {b x} : x ∈ V.win b → (stave.wing b).canvas (V.seat b x) = 1
  opt {b x} : x ∈ V.win b → (stave.wing b).opt 0 (V.seat b x) 0 = 1

end Vega

/-! ## Steering -/

/-- Two target moments (in cylinder density units). Zeroth moment
approximately transverse-traceless; no condition on first moment.
Each defined on the whole plane with regularity and price control. -/
structure Offer (P : Pier) (k t : ℝ) where
  ρ : K
  inc : KV 2 → KMat 3 3
  slope : KV 2 → KMat 3 3
  radius : ρ ∈ Set.Icc 0 (0.27 * P.p)
  base : Two.Stress P.T k inc
  top : Two.Stress P.T k slope
  approx : Two.ApproxTT ρ (k + t) inc

/-- Moment update eats the offered zeroth moment and, modulo Lie
derivative and trace, the first. -/
def Offer.Met {k t} (o : Offer P k t) (b : Bool) (a p : ℝ) (D : Layer) : Prop :=
  (∀ z ∈ Two.disk o.ρ, Price p (o.inc z + P.moment b D 0 z)) ∧
  ∃ (X : KV 2 → KV 3) (f : KV 2 → K),
    Two.Regular P.T a X ∧ Two.Regular P.T a f ∧
    ∀ z ∈ Two.disk o.ρ,
      Price p (Two.lower z (o.slope z + P.moment b D 1 z) -
        (Two.lieCov X z + f z • Two.gamma z))

/-- Ideal negative null-square load of a voice.
`h` is the price of the steering energy. -/
def heat (V : Vega P) (h : ℝ) (w : Voice) (x : KV 4) : KMat 4 4 :=
  (-mon h) • (∑ b, (w b x)^2 • V.ray b x)

structure Vocal (V : Vega P) (h : ℝ) (w : Voice) : Prop where
  price : Price 0 w
  time (b x) : AxK.StationaryAt (w b) x
  lifts (b) : Lifts (w b)
  wide (b x) : Hol (w b) (P.box P.T x)
  support {b x} : w b x ≠ 0 → x ∈ V.win b
  pale {b x} : x ∈ V.win b → x ∉ tip P →
    difZ (w b ∘ V.pos b) (V.addr b x) (Pi.single 3 1) = 0
  heats : Lifts (heat V h w)

/-- The booked toric load, in the same sign convention as the
effective load. Uses an especially small width fee `w`. -/
structure Resonant (P : Pier) (g : Layer) (w h : ℝ) (J : Layer) : Prop where
  symm (x) : (J x).IsSymm
  toric (x) : AxK.ToricAt J x
  rev (x) : AxK.ReversibleAt J x
  lifts : Lifts J
  wide (x) : Hol J (P.box w x)
  price : Price h J
  support {x} : J x ≠ 0 → x ∈ strip P
  conservation {x} : x ∉ tip P → EE.Spot.divDen g J x = 0

end

/-- `w`: decoding and reservation width; `gain`: minimum start margin
in steering; `extra`: moment precision gain; `model`: geometric accuracy. -/
structure Rates where
  w : ℝ
  gain : ℝ
  extra : ℝ
  model : ℝ

structure Climate [Zoom] (P : Pier) (r : Rates) (g : Layer) : Prop where
  pos : 0 < r.w
  wide : 1e8 * r.w ≤ P.T
  medium : 1e8 * P.T ≤ r.gain
  large : 1e8 * r.gain ≤ r.extra
  fine : 1e8 * r.extra ≤ r.model
  spin : 0 < P.s ∧ High 0 P.s
  grain : ∃ p : ℝ, 0 < p ∧ p ≤ 1 / 10^120 ∧ p ≤ Two.radius / 100 ∧
    P.p = K.real p ∧ P.ep = K.real (Real.sqrt p * p)
  metric (x) : EE.Spot.IsMetricAt g x
  toric (x) : AxK.ToricAt g x
  rev (x) : AxK.ReversibleAt g x

/-- Play with ideal loads. An invariant set of programs; a starting
program close in moments to a reservation; incremental steering from
*any* program in the set, with price control even on the voice itself.
This last estimate lets the effective equation use lots of steering:
its higher-order errors will be incremental too. -/
structure Game [Zoom] {P : Pier} (V : Vega P) (r : Rates) (g : Layer)
    (h : ℝ) (J : Layer) (S : Set Voice) : Prop where
  reserved : Resonant P g r.w h J
  vocal {w} : w ∈ S → Vocal V h w
  init : ∃ w ∈ S, ∀ b z, z ∈ disk P → ∀ i ≤ 1,
    Price (h + r.extra) (P.moment b (heat V h w - J) i z)
  steer {w} : w ∈ S → ∀ {k}, h + r.gain ≤ k → ∀ o : Bool → Offer P k r.extra,
    ∃ w' ∈ S, Price (k - h - r.gain / 1000) (w' - w) ∧
    ∀ b, (o b).Met b (k - r.gain / 1000) (k + r.extra) (heat V h w' - heat V h w)

class Theory : Prop where
  play [Zoom] {P : Pier} {V : Vega P} {r : Rates} {g : Layer} :
    Climate P r g → V.Good g r.w r.model → ∀ h, ∃ J S, Game V r g h J S

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs
