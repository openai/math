module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutGateway
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShadow

/-!
# Glider slots at an emission layout

ADS demit: interface between choice/construction of glider modes and
the wave station solve. Coordinates and envelopes as in `Wave.Ingress`.

* The `Book` carries information on the primaries and a linear solution
  operation for every (pure nonempty glider) sector: response `get`,
  residual reading `ring`, and density of the residual via `mark`.
  The specification uses a given linearized equation operator in the
  pocket chart as a parameter. This avoids tying it to details of how
  differential equations on envelopes are implemented in the station.
* `Geometry`: on each halo the carrier gradients have common leading
  direction given by the true glider covector, with coefficients
  gratifyingly free of short additive relations. We also record an
  increment bound useful for long echo integrals.
* `Act`: solution operation in a light gauge, modulo the residual and a
  constraint. One scalar profile of the slow angle for each primary,
  including the opposite primary. Two versions: ordinary (false), or
  with the residual sent to the aperture (true). Lifting and prices.
* `Pilot`: extra information on unit columns, seals (densities),
  normalization, response to a slow launch. In particular the glint:
  explicit leading Gaussian with circular polarization.

All slot controls themselves may be complex; conjugacy handles reality
at the wave level. The conjugation law is needed on legitimate inputs
only; likewise other properties except linearity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

namespace Chance
variable (c : Chance)

/-- Emission Penrose scale. -/
abbrev penScale := mon (c.ω * 0.5)

/-- Small fee on account of geometry of annulus charts. -/
abbrev gleamFee := c.f / c.m.v 244.2

/-- Glider velocity in pocket coordinates. -/
def tangent (u : K4) : K4 :=
  let v := c.b.vel (c.b.pocket u)
  ![v 0 / c.b.red / c.b.pocketUnit, v 1 * 3 / c.b.pocketUnit, 0, c.b.a]

/-- Reference glider covector field. -/
def apex (u : K4) : K4 :=
  (c.b.a ^ 2)⁻¹ • (c.b.gPocket u *ᵥ c.tangent u)

/-- Endpoint relation along a glider (for echo increments). -/
def stepAlong (a : K4) (h : K) (b : K4) : Prop :=
  let q := c.b.pocket a
  let p := q 2
  |h| ≤ 20 * c.b.a ∧
    c.b.pocket b = c.b.gauss p (c.b.ungauss p q + (h / c.b.a) • c.b.drift p)

def slowAngle (p : Pair) : K := p.2 + c.y.time.slow * p.1

end Chance

namespace Kiosk
variable (k : Kiosk)

def locus (i : k.Stop) : K := k.c.b.atDepth (k.xSlot i)

def across (i : k.Stop) (x : K) : K :=
  (x - k.xSlot i) / (k.c.b.a * k.c.penScale)

end Kiosk

namespace Gateway

/-- Axial frequency in Penrose coordinates. -/
def charge (f : Gateway) (i : f.Glider) : K :=
  f.c.penScale ^ 2 * f.c.b.cu (f.locus i.1) * (f.g i).freq

end Gateway

namespace Register.Label
variable {r : Register}

structure Gliding (ℓ : r.Label) : Prop where
  noD : ℓ.D = 0
  noE : ℓ.E = 0
  hasG : ℓ.G ≠ 0

def ForPin (ℓ : r.Label) : Prop :=
  ∃ j, ℓ = .primary j 1 ∨ ℓ = .primary j (-1)

end Register.Label

namespace Glider

abbrev GLine := Place → KM
abbrev Rhythm := K → KC

/-- Primary optics and slot solver. -/
structure Book (f : Gateway) where
  get : Bool → f.register.Label → GLine × Rhythm →ₗ[KC] GLine
  ring : f.register.Label → GLine × Rhythm →ₗ[KC] Rhythm
  mark : Bool → f.register.Label → Rhythm →ₗ[KC] GLine
  /-- Ground column at the primary. -/
  wave : f.Glider → K × K → KM
  /-- Density for unit residual there. -/
  pin : f.Glider → K × K → KM
  impedance : f.Glider → K
  /-- Normalization of the pairing. -/
  mass : f.Glider → K
  /-- Width coefficient of the Gaussian, positive real part. -/
  rate : f.Stop → K → KC
  /-- Polarization. -/
  pol : f.Glider → K → KM

structure Light (h : KM) : Prop where
  symm : h.IsSymm
  axial (i) : h 1 i = 0

def lightTest (h : KM) : KM :=
  Matrix.of fun i j => if i = 1 ∨ j = 1 then 0 else h i j

structure Beats (c : Chance) (a : Rhythm) : Prop where
  regular : UniformZ c.η a
  deck {y} : Turn y → ∀ t, a (t + y) = a t

/-- Appreciable in the ordinary standard-part sense. -/
def Bright (x : K) : Prop := Limited x ∧ ¬ Shadows x 0

/-! ## Carrier geometry -/

def LocalWord (k : Kiosk) (i : k.Stop) (w : J.Word k.Glider) : Prop :=
  ∀ j, w j ≠ 0 → j.1 = i

structure Apex (c : Chance) (u : K4) : Prop where
  null : c.apex u ⬝ᵥ ((c.b.gPocket u)⁻¹ *ᵥ c.apex u) = 0
  price : Price (-c.gleamFee) (c.apex u)
  axis : Low c.gleamFee (c.apex u 1)
  future : Pos c.gleamFee (((c.b.gPocket u)⁻¹ *ᵥ c.apex u) 0)
  meridian (sgn) : Low c.gleamFee (c.apex u ⬝ᵥ Geo.forward (c.b.gPocket u) sgn 0)

/-- At a halo point we compare the scaled phase gradient with the reference
glider covector *there*, including a sharper estimate when tested on
the glider velocity. -/
structure Focus (f : Gateway) (j : f.Glider) (u : K4) : Prop where
  direction : Price ((0.4 - 0.511 * RoadRates.κ) * f.c.ω)
    ((mon f.c.ω) • (f.g j).momentum f.c u - f.charge j • f.c.apex u)
  tangent : Price ((0.8 - 1.022 * RoadRates.κ) * f.c.ω)
    (mon f.c.ω * ((f.g j).momentum f.c u ⬝ᵥ f.c.tangent u))

structure Geometry (f : Gateway) : Prop where
  apex {u} : Price (0.01 * f.c.ω) (u 2) → Apex f.c u
  focus {j u} : f.c.Halo (f.xSlot j.1) (u 2) → Focus f j u
  momentum {u} : Price (0.01 * f.c.ω) (u 2) → ∀ j,
    Price (-f.c.gleamFee) (mon f.c.ω • (f.g j).momentum f.c u)
  positive (j) : 0 < f.charge j
  charges : Lifts f.charge
  clear {w : J.Word f.Glider} {i} : LocalWord f.toKiosk i w →
    w.len ≤ f.c.m.v 242.1 → w ≠ 0 →
      Bright (w.dot f.charge) ∧
      ExactPrice 0 ((w.dot fun j => (f.g j).freq) / (f.c.G * f.c.mz))
  echo {u v u' v' : K4} {h j} :
    f.c.Halo (f.xSlot j.1) (u 2) →
    High f.c.hiWidth (v 2 - u 2) → High f.c.yCore (v 3 - u 3) →
    f.c.stepAlong u h u' → f.c.stepAlong v h v' →
    let φ := (f.g j).phase f.c 0
    High 0 ((φ v' - φ v) - (φ u' - φ u))

/-! ## Slot action -/

/-- A launch (or residual reading), at payload bound `n`. -/
structure Ringing (f : Gateway) (n : ℕ) (ℓ : f.register.Label) (a : Rhythm) : Prop where
  beats : Beats f.c a
  pin : a ≠ 0 → 0 < n ∧ ℓ.ForPin

/-- Demand (or response, or density). -/
structure OnLane (f : Gateway) (n : ℕ) (ℓ : f.register.Label) (b : GLine) : Prop where
  lifts : Lifts b
  symm (z) : (b z).IsSymm
  lane : f.road.LaneAt n ℓ .regular b

structure Ask (f : Gateway) (n : ℕ) (ℓ : f.register.Label) (b : GLine) (a : Rhythm) : Prop where
  size : n ≤ f.c.wall
  gliding : ℓ.Gliding
  demand : OnLane f n ℓ b
  launch : Ringing f n ℓ a

abbrev Operator (f : Gateway) := f.register.Label → GLine → GLine

namespace Book
variable {f : Gateway} (q : Book f)

/-- Solution and residual. Same ringing for either solver; sent to
a different location in rescue mode. -/
structure Reply (L : Operator f) (r : Bool) (n : ℕ) (ℓ : f.register.Label)
    (b : GLine) (a : Rhythm) : Prop where
  lane : OnLane f n ℓ (q.get r ℓ (b, a))
  light (z) : Light (q.get r ℓ (b, a) z)
  bell : Ringing f n ℓ (q.ring ℓ (b, a))
  solves (z) : lightTest (L ℓ (q.get r ℓ (b, a)) z + b z) =
    lightTest (q.mark r ℓ (q.ring ℓ (b, a)) z)
  get_star :
    q.get r (-ℓ) (star b, star a) = star (q.get r ℓ (b, a))
  ring_star :
    q.ring (-ℓ) (star b, star a) = star (q.ring ℓ (b, a))
  price {p} : Price p b → Price p a →
    Price (p - 100 * f.c.ω) (q.get r ℓ (b, a)) ∧
    Price (p - 100 * f.c.ω) (q.ring ℓ (b, a))

structure Signal (r : Bool) (n : ℕ) (ℓ : f.register.Label) (a : Rhythm) : Prop where
  lane : OnLane f n ℓ (q.mark r ℓ a)
  rescue : r = true → ∀ z, q.mark r ℓ a z ≠ 0 → f.c.d.Ap f.c.b 510 z.2.2
  mark_star : q.mark r (-ℓ) (star a) = star (q.mark r ℓ a)
  price {p} : Price p a → Price (p - 100 * f.c.ω) (q.mark r ℓ a)

structure Act (L : Operator f) : Prop where
  reply (r) {n ℓ b a} : Ask f n ℓ b a → q.Reply L r n ℓ b a
  signal (r) {n ℓ a} : Ringing f n ℓ a → q.Signal r n ℓ a
  arc (r) {n ℓ} {b : K → GLine} {a : K → Rhythm} :
    (∀ t ∈ delta, Ask f n ℓ (b t) (a t)) →
    (∀ z, Arc fun t => b t z) → (∀ z, Arc fun t => a t z) →
      (∀ z, Arc fun t => q.get r ℓ (b t, a t) z) ∧
      (∀ z, Arc fun t => q.ring ℓ (b t, a t) z) ∧
      (∀ z, Arc fun t => q.mark r ℓ (a t) z)
  lift (r) {U V : Type} [Reps U V] {s : Set U} {n p}
      {ℓ : U → f.register.Label} {b : U → GLine} {a : U → Rhythm} :
    (∀ u ∈ s, Ask f n (ℓ u) (b u) (a u)) →
    (∀ u ∈ s, Price p (b u) ∧ Price p (a u)) →
    LiftsOn ℓ s →
    LiftsOn (Function.uncurry b) (s ×ˢ Set.univ) →
    LiftsOn (Function.uncurry a) (s ×ˢ Set.univ) →
      LiftsOn (fun x => q.get r (ℓ x.1) (b x.1, a x.1) x.2) (s ×ˢ Set.univ) ∧
      LiftsOn (fun x => q.ring (ℓ x.1) (b x.1, a x.1) x.2) (s ×ˢ Set.univ) ∧
      LiftsOn (fun x => q.mark r (ℓ x.1) (a x.1) x.2) (s ×ˢ Set.univ)

end Book

/-! ## Columns and glints -/

def contract (a b : KM) : KC := ∑ i, ∑ j, a i j * b i j

structure Polarized (c : Chance) (u : K4) (e : KM) : Prop where
  light : Light e
  transverse : e *ᵥ (KC.ofK ∘ ((c.b.gPocket u)⁻¹ *ᵥ c.apex u)) = 0
  trace : contract e ((c.b.gPocket u)⁻¹.map KC.ofK) = 0
  null : let h := (c.b.gPocket u)⁻¹.map KC.ofK
    contract e (h * e * h) = 0
  positive : let h := (c.b.gPocket u)⁻¹.map KC.ofK
    Pos c.gleamFee (contract (star e) (h * e * h)).re

namespace Book
variable {f : Gateway} (q : Book f)

/-- Gaussian glint after stripping the carrier phase. -/
def glint (j : f.Glider) (z : K × K) : KM :=
  KC.exp (-f.charge j * q.rate j.1 z.2 * (f.across j.1 z.1) ^ 2) • q.pol j z.2

structure Prism (i : f.Stop) : Prop where
  limited (y) : Limited (q.rate i y)
  good (y) : 0 < (q.rate i y).re ∧ Bright (q.rate i y).re
  wide : UniformZ f.c.gleamFee (q.rate i)
  deck {z} : f.c.DeckY z → ∀ y, q.rate i (y + z) = q.rate i y

structure Column (j : f.Glider) : Prop where
  wave : q.get false (.primary j 1) (0, 1) = q.wave j ∘ Prod.snd
  pin : q.mark false (.primary j 1) 1 = q.pin j ∘ Prod.snd
  impedance : q.ring (.primary j 1) (0, 1) = fun _ => (q.impedance j : KC)
  small : Price (f.c.f * f.c.m.v 220) (q.impedance j)
  normalization : Pos (100 * f.c.ω) (q.mass j)
  yard : let d := f.c.b.a * (2 * K.pi)
    (∫ᶻ y in (0 : K)..d, ∫ᶻ x in (-1 : K)..1,
      contract (star (q.wave j (x, y))) (q.pin j (x, y))) = d * q.mass j
  core {x y} : (q.wave j (x, y) ≠ 0 ∨ q.pin j (x, y) ≠ 0) →
    Price 0 (f.across j.1 x)
  glow : f.road.LaneAt 1 (.primary j 1) .glow (q.wave j ∘ Prod.snd)
  pin_glow : f.road.LaneAt 1 (.primary j 1) .glow (q.pin j ∘ Prod.snd)
  price : Price (-f.c.gleamFee) (q.pol j)
  wide : UniformZ f.c.gleamFee (q.pol j)
  deck {z} : f.c.DeckY z → ∀ y, q.pol j (y + z) = q.pol j y
  polar {u} : u 2 = f.xSlot j.1 → Polarized f.c u (q.pol j (u 3))
  approximation : Price (0.05 * f.c.ω) (q.wave j - q.glint j)

/-- To leading order a slow launch (or residual) is just multiplication. -/
structure Slow (j : f.Glider) (a : Rhythm) (p : ℝ) : Prop where
  wave : Price (p + f.c.f * f.c.m.v 234.5)
    (q.get false (.primary j 1) (0, a) -
      fun z => a (f.c.slowAngle z.1) • q.wave j z.2)
  ring : Price (p + f.c.f * f.c.m.v 234.5)
    (q.ring (.primary j 1) (0, a) - q.impedance j • a)
  pin : Price (p + f.c.f * f.c.m.v 234.5)
    (q.mark false (.primary j 1) a -
      fun z => a (f.c.slowAngle z.1) • q.pin j z.2)

structure Pilot : Prop where
  column (j) : q.Column j
  prism (i) : q.Prism i
  slow (j) {a p} : Beats f.c a → Price p a → q.Slow j a p
  lift_wave : Lifts (Function.uncurry q.wave)
  lift_pin : Lifts (Function.uncurry q.pin)
  lift_impedance : Lifts q.impedance
  lift_mass : Lifts q.mass
  lift_rate : Lifts (Function.uncurry q.rate)
  lift_pol : Lifts (Function.uncurry q.pol)

structure OK (L : Operator f) : Prop where
  geometry : Geometry f
  act : q.Act L
  pilot : q.Pilot

end Book
end Glider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
