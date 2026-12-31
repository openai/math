module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Core
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Optical torus: cylinder variables and the normal form

The cylinder uses polar coordinates on the meridian; it is *also* spinning so as
to keep the primary phase at rest. With time `T` and spatial coordinates `ζ`, `φ`, `x`
the phases are

`ζ+φ` and `uT+rζ+vφ`.

Also `φ/L` is the polar angle. The axial angle (in the lab) goes into `ζ`.
Coordinate `x` is scaled meridian *radius*, not log-radius.

This file sets up an intermediate goal for the optical problem:
from a certain class of energy graphs, get a resonance normal form
that is also good for long-term storage. This last issue is important:
we want to be able to store a Hamiltonian and recall it together with
an exact integral through indefinitely many renewals.

ADS end of ttorus (normal form through almost-parallel directions).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc

/-- Cylinder constants. `τ=t^100`; q the radial frequency scale; L signed.
Edge is a big number controlling the cutoff in momentum. -/
structure Rig (F : Type) where
  t : F
  q : F
  L : F
  u : F
  r : F
  v : F
  edge : F

abbrev Triple (F : Type) := Fin 3 → F
abbrev DeckPt (F : Type) := Plate.Pt F

section
variable {F : Type}

def triple (a b c : F) : Triple F := ![a, b, c]
def basept (t ζ φ x : F) : Fin 4 → F := ![t, ζ, φ, x]

@[simp] theorem triple_0 (a b c : F) : triple a b c 0 = a := rfl
@[simp] theorem triple_1 (a b c : F) : triple a b c 1 = b := rfl
@[simp] theorem triple_2 (a b c : F) : triple a b c 2 = c := rfl
@[simp] theorem basept_0 (t a b c : F) : basept t a b c 0 = t := rfl
@[simp] theorem basept_1 (t a b c : F) : basept t a b c 1 = a := rfl
@[simp] theorem basept_2 (t a b c : F) : basept t a b c 2 = b := rfl
@[simp] theorem basept_3 (t a b c : F) : basept t a b c 3 = c := rfl

/-- Scaled meridian radius. -/
def pos (z : DeckPt F) : F := z.1 3

def P (z : DeckPt F) : F := z.2 0
def J (z : DeckPt F) : F := z.2 1
def b (z : DeckPt F) : F := z.2 2

variable [Field F]

def j (z : DeckPt F) : F := J z / P z

def move (t ζ φ : F) (z : DeckPt F) : DeckPt F := (z.1 + basept t ζ φ 0, z.2)

namespace Rig
variable (s : Rig F)

def τ := s.t^100

/-- Scaled radial momentum. -/
def k (z : DeckPt F) : F := b z / (s.q * P z)

/-- Angles: parallel phase, meridian angle (the offset-frequency variable),
other phase; in radians. -/
def angles (z : DeckPt F) : Triple F :=
  triple (z.1 1 + z.1 2) (z.1 2 / s.L)
    (s.u * z.1 0 + s.r * z.1 1 + s.v * z.1 2)

def translate (a : Triple F) : DeckPt F → DeckPt F :=
  let φ := s.L * a 1
  let ζ := a 0 - φ
  move ((a 2 - s.r * ζ - s.v * φ) / s.u) ζ φ

/-- Characteristic frequencies in `ζ`, `φ`, radial angle; input frequencies
use `ζ+φ`, `φ/L`, radial angle. -/
def freq (n : Triple F) : Triple F :=
  triple (n 0) (n 0 + n 1 / s.L) (n 2)

variable [LinearOrder F]

/-- Factors in this condition can all be interpreted over the ordinary reals.
Use of a year long after initial construction needn't imply e.g. infinitesimal `t`. -/
structure Bounds : Prop where
  t_pos : 0 < s.t
  small : s.t ≤ 1/1000
  q : s.t ≤ s.q ∧ s.q ≤ s.t⁻¹
  L : (s.t^299)⁻¹ ≤ |s.L| ∧ |s.L| ≤ (s.t^301)⁻¹
  u : s.t ≤ s.u ∧ s.u ≤ s.t⁻¹
  r : |s.r| ≤ s.t⁻¹
  v : |s.v| ≤ s.t⁻¹
  edge : s.t⁻¹ ≤ s.edge

def Table (a : F) (z : DeckPt F) : Prop :=
  |s.t^60 * pos z| ≤ a ∧ |j z| ≤ a * s.edge ∧ |s.τ * s.k z| ≤ a * s.edge

end Rig
end

variable [Zoom]

abbrev E := DeckPt K
abbrev D := K × K

def circle : K := 2*K.pi

def spin (t : K) (v : D) : D :=
  (t.cos*v.1 + t.sin*v.2, -(t.sin*v.1) + t.cos*v.2)

def sqSize (v : D) := v.1^2 + v.2^2

/-- Average along an ordinary oscillator orbit. -/
def mean (v : D) (f : D → K) : K :=
  ∫ᶻ a, f (spin (circle*a) v) ∂unitZ

def primitive (v : D) (f : D → K) : K :=
  circle * (∫ᶻ a, a * f (spin (circle*a) v) ∂unitZ)

def strip : Set E := {z | 0 < P z ∧ ExactPrice 0 (P z)}

def Conic (f : E → K) : Prop :=
  ∀ ⦃z r⦄, 0 < P z → 0 < r → f (Plate.zoom r z) = r * f z

/-- Tests periodicity in phase translations hereafter parametrized in cycles. -/
def Rig.act (s : Rig K) (a : Triple K) := s.translate (circle • a)

def Deck (s : Rig K) (f : E → K) : Prop :=
  ∀ ⦃z⦄, 0 < P z → ∀ ⦃a⦄, CartInt a → f (s.act a z) = f z

structure Written {A B R S : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
    [Prices B] [Arcs B] [Reps A R] [Reps B S] (f : A → B) (U : Set A) (w : ℝ) : Prop where
  lifts : LiftsOn f U
  hol (x) : x ∈ U → Hol f (disc w x)
  paid (x) : x ∈ U → Price (-w) (f x)

/-! ## The action

A radial oscillator *defined* by a density. It supplies a third action and
a circle action `turn` rotating about its axis. In coordinates `x,y,k`:

* actual radius variable `x` is (X(y,j));
* (D=X_y>0) (density);
* in the (y,k) plane the orbits are circles, but the turn angle and ordinary
  circle angle differ by a periodic correction (`delay`);
* also `ζ`, `φ` get shifts, to make it exactly a Hamiltonian flow.

Spatial canonical coordinates are still `ζ`, `φ`, `x` and momenta `P`, `J`, `b`.

Only storing the density and the position of the zero is useful to us for a
strong stability reason: they do not have to satisfy any exact equations.
-/

structure Rotor where
  center : K → K
  density : K × K → K

namespace Rotor
variable (g : Rotor) (s : Rig K)

/-- We also use this condition with room to spare (e smaller). -/
structure Ok (e : K) (w : ℝ) : Prop where
  center : Written g.center Set.univ w
  density : Written g.density Set.univ w
  center_le (x) : |g.center x| ≤ e
  density_le (y) : e⁻¹ ≤ g.density y ∧ g.density y ≤ e

def X (j y : K) : K :=
  g.center j + y * (∫ᶻ a, g.density (j, y*a) ∂unitZ)

def Xj (j y : K) := difZ (fun i => g.X i y) j 1

def Y (j x : K) : K := Classical.epsilon fun y => g.X j y = x

def point (z : E) : D :=
  (g.Y (j z) (pos z), s.k z)

def densityMean (j : K) (v : D) : K :=
  mean v (fun u => g.density (j, u.1))

def moment (j : K) (v : D) : K :=
  mean v (fun u => u.1 * g.X j u.1)

def momentJ (j : K) (v : D) : K :=
  mean v (fun u => u.1 * g.Xj j u.1)

/-- Third action. -/
def I (z : E) : K := P z * s.q * g.moment (j z) (g.point s z)

def lag (j : K) (v : D) : K := g.density (j,v.1) / g.densityMean j v

def speedJ (j : K) (v : D) :=
  s.q * (g.momentJ j v - v.1 * g.Xj j v.1 / g.lag j v)

def speedP (j : K) (v : D) :=
  s.q * (g.moment j v - v.2 ^ 2 * g.densityMean j v) - j * g.speedJ s j v

def delay (j : K) (v : D) : K := primitive v (g.lag j)

def shiftP (j : K) (v : D) : K :=
  primitive v (fun u => g.lag j u * g.speedP s j u)

def shiftJ (j : K) (v : D) : K :=
  primitive v (fun u => g.lag j u * g.speedJ s j u)

def angle (j : K) (v : D) (t : K) : K :=
  Classical.epsilon fun a => a + g.delay j (spin a v) = t + g.delay j v

/-- The Hamiltonian flow of `I` by parameter `t` (radians). -/
def turn (t : K) (z : E) : E :=
  let j := j z
  let v := g.point s z
  let u := spin (g.angle j v t) v
  (basept (z.1 0)
    (z.1 1 + (g.shiftP s j u - g.shiftP s j v))
    (z.1 2 + (g.shiftJ s j u - g.shiftJ s j v))
    (g.X j u.1),
   triple (P z) (J z) (s.q * P z * u.2))

/-- The torus action, in cycles. Coordinates correspond to the parallel phase,
meridian angle offset, radial turn. Doesn't change time and can be used for
fields that have already been made autonomous. -/
def wheel (a : Triple K) (z : E) :=
  let φ := s.L * (circle * a 1)
  move 0 (circle * a 0 - φ) φ (g.turn s (circle * a 2) z)

def onDisk (m : K) (z : E) : Prop :=
  (j z - 1)^2 ≤ (s.t^90)^2 * m^2 ∧ sqSize (g.point s z) ≤ m^2

end Rotor

/-! ## Payload and resonance normal form -/

/-- The payload of one cylinder patch. -/
structure Sheet where
  rotor : Rotor
  tempo : K × D → Triple K
  first : E → K
  second : E → K
  target : E → K

structure Save (s : Rig K) (f : E → K) (w : ℝ) : Prop where
  conic : Conic f
  deck : Deck s f
  data : Written f strip w

/-- Low bounds through two derivatives at P=1. These suffice for canonical
maps from the generator. -/
def Small (ε : K) (f : E → K) : Prop :=
  Plate.Neat {z | P z = 1} ε f

structure SaveMix (s : Rig K) (f : E → K) (w : ℝ) : Prop extends Save s f w where
  small : Small (1/10^9) f
  support : ∀ ⦃z⦄, 0 < P z → f z ≠ 0 → s.Table 1 z

def Autonomous (f : E → K) : Prop :=
  ∀ ⦃z⦄, 0 < P z → ∀ t, f (move t 0 0 z) = f z

def ToricAt (f : E → K) (z : E) : Prop :=
  ∀ t ζ, f (move t ζ 0 z) = f z

/-- Fourier coefficient restricted to a torus orbit. -/
def mode (act : Triple K → E → E) (f : E → K) (n : Triple K) (z : E) : KC :=
  fourierCoeffZ (fun a => KC.ofK (f (act a z))) n

namespace Sheet
variable (g : Sheet) (s : Rig K)

def omega (z : E) : Triple K :=
  fun i => mean (g.rotor.point s z) (fun u => g.tempo (j z, u) i)

def beat (n : Triple K) (z : E) : K := s.freq n ⬝ᵥ g.omega s z

/-- Alignment gap squared, at a mode with n₀ ≠ 0. -/
def gap (n : Triple K) (z : E) : K :=
  (j z - s.freq n 1 / n 0)^2 +
    (g.rotor.I s z / P z - n 2 / n 0)^2

structure Stored (w : ℝ) : Prop where
  rotor : g.rotor.Ok ((s.t^18)⁻¹) w
  tempo : Written g.tempo Set.univ w
  φ_bounds (x) : s.t ≤ g.tempo x 1 ∧ g.tempo x 1 ≤ s.t⁻¹
  turn_lower (x) : s.t ^ 220 ≤ g.tempo x 2
  first : SaveMix s g.first w
  second : SaveMix s g.second w
  target : Save s g.target w
  autonomous : Autonomous g.target
  support : ∀ ⦃z⦄, 0 < P z → g.target z ≠ 0 → s.Table 8 z

/-- The spectral test for terms of the normal form. Here the charge is
`n 0` and (`freq n`) is the vector of frequencies along the three actions.
Charged modes must be in resonance, the actions must stay clear of their line,
and there are also cutoffs (on the carrier frequency, angular offset,
radial harmonic respectively). -/
structure Resonance (n : Triple K) (z : E) : Prop where
  charged : n 0 ≠ 0
  charge : |n 0| ≤ s.t⁻¹
  offset : |n 1| ≤ s.t⁻¹
  radial : |n 2| ≤ (s.t^500)⁻¹
  near : |g.beat s n z| ≤ s.t^999
  clear : s.t^4000 ≤ g.gap s n z

structure Normal : Prop where
  outer : ∀ ⦃z⦄, 0 < P z →
    ¬ g.rotor.onDisk s ((s.t^3)⁻¹) z → ToricAt g.target z
  inner : ∀ ⦃z⦄, 0 < P z → g.rotor.onDisk s ((s.t^6)⁻¹) z →
    ∀ ⦃n⦄, CartInt n → n ≠ 0 → mode (g.rotor.wheel s) g.target n z ≠ 0 →
      g.Resonance s n z

/-- Matching the supplied Hamiltonian by two time-preserving canonical changes.
`first`, `second` are the two generating functions in mixed coordinates.
Signs: `target = source graph + dt (generator)`. -/
def Matches (H : E → K) : Prop :=
  ∀ z y, 0 < P z → 0 < P y →
    0 < P (Plate.src g.first z) →
    s.Table 5 (Plate.src g.first z) →
    Plate.dst g.first z = Plate.src g.second y →
    g.target (Plate.dst g.second y) =
      H (Plate.src g.first z) + Plate.dt g.first z + Plate.dt g.second y

end Sheet

/-! ## Hamiltonian class for the normal form

We need a radial model up to small errors, sharp widths, a spectral
condition and a directional cutoff on charges.

In particular, the error bound is stronger through the parallel cone.
In this formulation we do *not* need extra powers of smallness for
pure harmonics there. -/

structure Model where
  rig : Rig K
  /-- exponent for t -/
  α : ℝ
  /-- exponent for h -/
  cost : ℝ
  h : K
  /-- scaled well -/
  W : K → K
  /-- radius at x=0 -/
  mid : K
  /-- energy factor -/
  c : K
  /-- centrifugal coefficient -/
  a : K
  /-- power -/
  S : K

namespace Model
variable (m : Model)

def pay : ℝ := 10^200 * m.α

def R (x : K) : K := m.mid + m.rig.τ^2 * x

def e (z : E) : K :=
  m.rig.τ^2 * (m.W (pos z) + m.rig.k z ^ 2 / 2)
    + (j z ^ 2 - 1) * m.a / (2 * m.R (pos z) ^ 2)

def y (z : E) : K := ((1 + 4 * (m.h^2*m.S*m.e z)).sqrt - 1) / 2

def H₀ (z : E) : K := P z * m.c * m.y z

/-- Possible carrier slopes here correspond to the desired inclination windows. -/
def Hot (z : E) : Prop :=
  Price 0 (pos z) ∧ (Shadows (m.y z) 0 ∨ Shadows (m.y z) (199/2))

def wellDomain : Set K := {x | Price (-(70*m.α)) x}

def domain : Set E :=
  {z ∈ strip | pos z ∈ m.wellDomain ∧
    Limited (m.h * j z) ∧ Limited (m.h * (m.rig.τ * m.rig.k z))}

def W' (x : K) := difZ m.W x 1

def W'' (x : K) := difZ m.W' x 1

/-- Shadow well and radial action gap. -/
structure Limits (q₀ : ℝ) (w : ℝ → ℝ) : Prop where
  q_pos : 0 < q₀
  q : Shadows m.rig.q q₀
  smooth : ContDiff ℝ 2 w
  convex (x) : 0 < deriv (deriv w) x
  reads : ∀ {x u}, Shadows x u →
    Shadows (m.W x) (w u) ∧
    Shadows (m.W' x) (deriv w u) ∧
    Shadows (m.W'' x) (deriv (deriv w) u)
  gap : Irrational (q₀ / Real.pi * ∫ x, Real.sqrt (-2 * w x))

def Strong (x : K) : Prop := ∃ r : ℝ, 0 < r ∧ Shadows x r

structure Sound : Prop where
  bounds : m.rig.Bounds
  α : 0 < m.α
  t : ExactPrice m.α m.rig.t
  cost : m.pay ≤ m.cost
  h_pos : 0 < m.h
  h : ExactPrice m.cost m.h
  a : Strong m.a
  S : Strong m.S
  c : Strong m.c
  v : Limited m.rig.v
  u : Shadows (m.rig.u - m.c * m.rig.r) 0
  r : ∃ r : ℝ, 0 < r ∧ Shadows m.rig.r r ∧ Irrational r
  mid : Shadows m.mid 1
  lifts : LiftsOn m.W m.wellDomain
  hol : ∀ x ∈ m.wellDomain, Hol m.W (disc 0 x)
  tails : ∃ B : ℝ, 0 < B ∧ ∀ x ∈ m.wellDomain,
    |m.W' x| ≤ K.real B ∧
    (K.real B ≤ x → (K.real B)⁻¹ ≤ m.W' x) ∧
    (x ≤ -K.real B → m.W' x ≤ -(K.real B)⁻¹)
  limits : ∃ q₀ w, m.Limits q₀ w
  edge : Strong (m.h * m.rig.edge)
  room : ∀ z ∈ m.domain, m.Hot z → m.rig.Table (1/4) z

def weight (z : E) : K :=
  m.h^2 * (1 + j z ^ 2 + (m.rig.τ * m.rig.k z) ^ 2)

/-- Only need deck on the working domain. -/
structure Admits (H : E → K) : Prop where
  conic : Conic H
  deck : ∀ z ∈ m.domain, ∀ ⦃a⦄, CartInt a → H (m.rig.act a z) = H z
  lifts : LiftsOn H m.domain
  hol : ∀ z ∈ m.domain, Hol H (disc 0 z)
  price : ∀ z ∈ m.domain, Price m.pay ((H z - m.H₀ z) / m.weight z)
  cold : ∀ z ∈ m.domain, ¬ m.Hot z → ToricAt H z
  spectrum : ∀ z ∈ m.domain, ∀ ⦃n⦄, CartInt n → mode m.rig.act H n z ≠ 0 →
    Limited (n 0) ∧ Price 0 (n 1) ∧ Limited (n 2)

end Model

/-- Goal at construction. At storage and later use we won't need the model
or even sheet normality; normality and matching are key *here* for making
sure our patch prescription exactly reproduces a piece of the desired energy. -/
class ReductionTheory : Prop where
  reduction [Zoom] (m : Model) (H : E → K) (ms : m.Sound) (hs : m.Admits H) :
    ∃ g : Sheet, g.Stored m.rig m.cost ∧ g.Normal m.rig ∧ g.Matches m.rig H

/-! ## Actuating the disk -/

/-- Spatial Hamiltonian vector (in particular *no* time component). -/
def field (f : E → K) (z : E) : E :=
  (Fin.cons 0 (Plate.dp f z), -Plate.dx f z)

def loose (v : ℝ) : ℝ := 10^30 * v

def tray (v : ℝ) : Set E :=
  {z ∈ strip | Price (-v) (pos z) ∧ Price (-v) z.2}

namespace Rotor

/-- Common width bounds. These are intentionally very loose. -/
structure PricesAt (g : Rotor) (s : Rig K) (v : ℝ) : Prop where
  X : Written (Function.uncurry g.X) {x | Price (-v) x} (loose v)
  Xj : Written (Function.uncurry g.Xj) {x | Price (-v) x} (loose v)
  Y : Written (Function.uncurry g.Y) {x | Price (-v) x} (loose v)
  densityMean : Written (Function.uncurry g.densityMean) {x | Price (-v) x} (loose v)
  moment : Written (Function.uncurry g.moment) {x | Price (-v) x} (loose v)
  momentJ : Written (Function.uncurry g.momentJ) {x | Price (-v) x} (loose v)
  point : Written (g.point s) (tray v) (loose v)
  I : Written (g.I s) (tray v) (loose v)
  turn : Written (fun p : K × E => g.turn s p.1 p.2 - p.2) {p | p.2 ∈ tray v} (loose v)

structure Open {A B R S : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
    [Arcs B] [Reps A R] [Reps B S] (f : A → B) (U : Set A) : Prop where
  lifts : LiftsOn f U
  holAt : ∀ ⦃x⦄, x ∈ U → HolAt f x

def region : Set E := {z | 0 < P z}

/-- Oscillator laws. -/
structure Action (g : Rotor) (s : Rig K) (e : K) (w : ℝ) : Prop where
  prices : ∀ {v}, w ≤ v → PricesAt g s v
  X_y (j y) : HasDifZ (g.X j) y 1 (g.density (j,y))
  XY (j x) : g.X j (g.Y j x) = x
  YX (j y) : g.Y j (g.X j y) = y
  X_le (j y) : |g.X j y| ≤ e + e * |y|
  densityMean_bounds (j v) : e⁻¹ ≤ g.densityMean j v ∧ g.densityMean j v ≤ e
  X : Open (Function.uncurry g.X) Set.univ
  Y : Open (Function.uncurry g.Y) Set.univ
  moment : Open (Function.uncurry g.moment) Set.univ
  point : Open (g.point s) region
  I : Open (g.I s) region
  turn : Open (Function.uncurry (g.turn s)) {p | p.2 ∈ region}
  densityMean_spin (j t v) : g.densityMean j (spin t v) = g.densityMean j v
  moment_spin (j t v) : g.moment j (spin t v) = g.moment j v
  momentJ_spin (j t v) : g.momentJ j (spin t v) = g.momentJ j v
  moment_eq (j v) : g.moment j v =
    mean v (fun u => u.2^2 * g.density (j, u.1))
  moment_deriv (j v i u) : HasDifZ (Function.uncurry g.moment) (j,v) (i,u)
    (i*g.momentJ j v + (v.1*u.1 + v.2*u.2)*g.densityMean j v)
  point_turn (t) : ∀ ⦃z⦄, 0 < P z →
    ∃ a, g.point s (g.turn s t z) = spin a (g.point s z)
  turn_zero : ∀ ⦃z⦄, 0 < P z → g.turn s 0 z = z
  turn_add (a b) : ∀ ⦃z⦄, 0 < P z →
    g.turn s (a+b) z = g.turn s a (g.turn s b z)
  turn_circle : ∀ ⦃a⦄, IntK a → ∀ ⦃z⦄, 0 < P z → g.turn s (circle*a) z = z
  turn_deriv : ∀ ⦃z⦄, 0 < P z →
    HasDifZ (fun t => g.turn s t z) 0 1 (field (g.I s) z)

end Rotor

class ActionTheory : Prop where
  action [Zoom] {g : Rotor} {s : Rig K} {e : K} {w : ℝ} : s.Bounds → g.Ok e w →
    1 ≤ e → 0 ≤ w → Low w s.t → Price (-w) e → g.Action s e w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray
