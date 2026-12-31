module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierDefs
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Incoming packet inventory at the final splitting

Interface for ADS `demit` (setup of the final fan) after attaining axial
phases by the earlier procedure of `dann` / F chapter D. See also F §F1.

There is a clock χ and each old packet is in some clock slot, on an
isolated ray crossing the exit surface. `Cast` packages these rays together
with axial labels and phase jets. `Cast.Clear` asks for:

* pocket-scale clock and Penrose frame estimates;
* exit clearance, purely in terms of the flat parabolas, including some
  room on either side in depth;
* phase compatibility, in particular **exact** addition in short label
  products along a ray;
* near-nullity and control of the propagation directions;
* size bounds and lifts (catalogues needn't be standard finite).

`Cast.Coat` describes scalar fields made of such packets and soft waves,
including width tests after stripping the rays' phases. It uses time and
angular translations as parameters. Thus e.g. we can assess the individual
Cartesian components of the translated tensor field, but still read exact
axial labels, avoiding low frequency shifts due to frame effects.

Conventions:

* pocket coordinates `(T,Z,x,Y)`; depth `x` increasing to active side;
* Penrose coordinates `(U,Z,X,s)`; see `E.Place.Frame`;
* computational `t,z` time and longitude (axial);
* sky `(τ,ζ,v)` includes translations of `t,z` and a passive angle;
* phases in cycles (`mod 1`), but time and axial frequencies angular.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide E.Place
open scoped Matrix

variable [Zoom]

section Rates

variable [Request] [Design] [Forecast] (y : Slip)

/-- Cost of the Penrose dilation. -/
abbrev d : ℝ := y.f * db y.page

/-- Slot radius. -/
def pulse : K := mon (y.f / y.page.v 242.4)

/-- Precision in transverse footprint. -/
abbrev pinch : ℝ := y.f / y.page.v 242.7 / 2

/-- Width for incident envelopes, in transverse units and in clock. -/
abbrev width : ℝ := y.f / y.page.v 241.09

/-- Fiber width charge. -/
abbrev time : ℝ := 2 * y.f * y.page.v 237 / y.page.v 240

/-- Approximate log-frequency. -/
abbrev old : ℝ := d y * c 13

/-- Length allowance in the old catalogue. -/
abbrev tests : ℕ := y.page.v 241.5

end Rates

/-! ## Phase polynomials -/

/-- A phase consists of a polynomial in Penrose coordinates (affine in
the fiber) and a passive twist. On an active lift ξ of the slot, we use
`P + k(ξ − χ)`. This is an exact phase, not just its differential. -/
structure Phase where
  energy : K
  z : K
  trans : Glass.XS K
  k : K

namespace Phase

instance : Zero Phase := ⟨⟨0, 0, 0, 0⟩⟩

instance : Neg Phase := ⟨fun p => ⟨-p.energy, -p.z, -p.trans, -p.k⟩⟩

instance : Add Phase := ⟨fun p q =>
  ⟨p.energy + q.energy, p.z + q.z, p.trans + q.trans, p.k + q.k⟩⟩

variable (p : Phase)

/-- Active phase (when keeping the passive shift fixed). -/
def base (q : KV 4) : K :=
  p.energy * q 0 + p.z * q 1 + MvPolynomial.eval (Glass.xs q) p.trans

/-- Phase on the packet as a function of clock lift and pocket coordinates. -/
def value (l : Lamp) (g : Glass) (ξ : K) (a : KV 4) : K :=
  p.base (g.back a) + p.k * (ξ - l.χ a)

/-- Active wave covector in Penrose coordinates. -/
def cov (q : KV 4) : KV 4 :=
  ![p.energy,
    p.z,
    MvPolynomial.eval (Glass.xs q) (MvPolynomial.pderiv 0 p.trans),
    MvPolynomial.eval (Glass.xs q) (MvPolynomial.pderiv 1 p.trans)]

def normalized (q : KV 4) : KV 4 :=
  p.energy⁻¹ • p.cov q

/-- Computational frequencies, with clock fixed. -/
def Carrier (b : Ann K) (l : Lamp) (g : Glass) (freq ax : K) : Prop :=
  ∀ u z : K,
    p.energy * u + p.z * z =
      p.k * l.M * g.stepT l u z +
        (freq * (g.stepT l u z * b.pocketUnit * b.red) +
         ax * (g.stepZ l u z * b.pocketUnit / 3)) / (2*K.pi)

/-- Carrier integer compatibility. -/
def Lattice (b : Ann K) (l : Lamp) (g : Glass) (spacing ax : K) : Prop :=
  ∃ n : K, IntK n ∧ p.Carrier b l g (spacing*n) ax

/-- Error control with given velocities. -/
structure Plane (b : Ann K) (l : Lamp) (g : Glass) (fee : ℝ) (vz vx : K) : Prop where
  close : ∀ q ∈ Glass.patch,
    Price fee (p.normalized q - ![1, -vz, -vx, (vz^2 + vx^2)/2])
  defect : ∀ q ∈ Glass.patch,
    Price fee
      (p.energy * (p.normalized q ⬝ᵥ ((g.metric b l q)⁻¹ *ᵥ p.normalized q)))

/-- Joint lifts for a family. -/
structure Public {A R : Type} [Reps A R] (f : A → Phase) : Prop where
  energy : Lifts (fun a => (f a).energy)
  z : Lifts (fun a => (f a).z)
  trans (v) : Lifts (fun a => (f a).trans.coeff v)
  k : Lifts (fun a => (f a).k)

end Phase

/-! ## Cast -/

/-- Layout. `code` is a slot ID within each ray. -/
structure Cast where
  lamp : Lamp
  glass : K → Glass
  Ray : Tablet
  eye : Ray → K
  sign : Ray → K
  vz : Ray → K
  vx : Ray → K
  bias : Ray → K
  slot : Ray → K
  Label : Tablet
  ray : Label → Ray
  code : Label → K
  len : Label → K
  ax : Label → K
  phase : Label → Phase

namespace Cast

variable (C : Cast)

/-- Glass at a ray. -/
def pane (r : C.Ray) : Glass := C.glass (C.eye r)

/-- Joint lifts (glass lifts separately). -/
structure Public : Prop where
  eye : Lifts C.eye
  sign : Lifts C.sign
  vz : Lifts C.vz
  vx : Lifts C.vx
  bias : Lifts C.bias
  slot : Lifts C.slot
  ray : Lifts C.ray
  code : Lifts C.code
  len : Lifts C.len
  ax : Lifts C.ax
  phase : Phase.Public C.phase

/-- Discriminant at depth x by the leading-order depth and angle formulas. -/
def discr (r : C.Ray) (x : K) : K :=
  ((C.pane r).α * C.vx r)^2 +
    4*(C.pane r).κ*((C.pane r).α * C.bias r - x/C.lamp.D^2)

/-- Branch s at depth x by the same formulas. -/
def branch (r : C.Ray) (x : K) : K :=
  ((C.pane r).α * C.vx r - C.sign r * K.sqrt (C.discr r x)) / (2*(C.pane r).κ)

/-- Angular position Y by the same formulas. -/
def angle (r : C.Ray) (x : K) : K :=
  C.eye r + C.lamp.D * (C.pane r).β * C.branch r x

variable [Request] [Design] [Forecast] (y : Slip) (b : Ann K)

/-- Clearance at each depth. -/
structure Separated (radius : K) : Prop where
  discr (r) {x} : |x| ≤ 3*y.nextDial.Ldiam → radius^2 ≤ C.discr r x
  disjoint {r r' x} : r ≠ r' → |x| ≤ 3*y.nextDial.Ldiam →
    (∀ v, Turn v → radius * C.lamp.D ≤ |C.angle r x - C.angle r' x + b.a * v|) ∨
    (∀ u, IntK u → 1.9 * pulse y ≤ |C.slot r - C.slot r' + u|)

/-- Length-filtered additive dictionary. -/
structure Closed : Prop where
  len_nonneg (a) : 0 ≤ C.len a
  len_zero {a} : C.len a = 0 → C.ax a = 0
  unique {a a'} : C.ray a = C.ray a' → C.ax a = C.ax a' → a = a'
  zero (r) : ∃ a, C.ray a = r ∧ C.ax a = 0 ∧ C.len a = 0 ∧ C.phase a = 0
  neg (a) : ∃ a', C.ray a' = C.ray a ∧ C.ax a' = -C.ax a ∧
    C.len a' = C.len a ∧ C.phase a' = -C.phase a
  add {a a'} : C.ray a = C.ray a' → C.len a + C.len a' ≤ tests y →
    ∃ j, C.ray j = C.ray a ∧ C.ax j = C.ax a + C.ax a' ∧
      C.len j ≤ C.len a + C.len a' ∧ C.phase j = C.phase a + C.phase a'

/-- Catalog and phase hypotheses. Here mz is axial spacing, lam the cosmological
term of the annulus, w the small width charge in the pocket geometry. -/
structure Clear (mz lam : K) (w : ℝ) : Prop where
  lamp : C.lamp.Clear b w (d y)
  clock : IntK (2*K.pi*C.lamp.M / (b.red * b.pocketUnit * y.time.inherited))
  lamp_freq : ExactPrice (-y.f / y.page.v 241.05) C.lamp.L
  array : ∃ tc patterns copatterns,
    Glass.Readable b w lam tc ∧
    LiftsOn (fun u => (tc (Glass.center u)).ratio) (Glass.eyes b) ∧
    Glass.ArrayOK b w (d y) lam tc C.lamp patterns copatterns C.glass

  published : C.Public
  count : Price (-100*d y) (tabCard C.Ray)
  count_label : Price (-100*d y) (tabCard C.Label)
  eye (r) : C.eye r ∈ Glass.eyes b
  aperture (r) : y.nextDial.Ap b 550 (C.eye r)
  sign (r) : |C.sign r| = 1
  vz (r) : Price (0.5*y.f / y.page.v 241) (C.vz r)
  vx (r) : Price 0 (C.vx r)
  bias (r) : Price 0 (C.bias r)
  separated : ∃ radius, 0 < radius ∧ ExactPrice 0 radius ∧ C.Separated y b radius

  closed : C.Closed y
  code (a) : IntK (C.code a)
  code_price (a) : Price (-0.0001*d y) (C.code a)
  code_inj {a a'} : C.ray a = C.ray a' → C.code a = C.code a' → a = a'
  ax (a) : IntK (C.ax a / mz)
  energy (a) : Price (-1.01 * old y) (C.phase a).energy
  energy_low {a} : C.ax a ≠ 0 → Low (-0.99 * old y) (C.phase a).energy
  degree (a) : (C.phase a).trans.totalDegree ≤ c 17
  coeff (a) {v} : v ≠ 0 → Price (-2 * old y) ((C.phase a).trans.coeff v)
  offset (a) : Price (-10 * old y) (C.phase a).k
  lattice (a) : (C.phase a).Lattice b C.lamp (C.pane (C.ray a)) y.time.inherited (C.ax a)
  plane {a} : C.ax a ≠ 0 →
    (C.phase a).Plane b C.lamp (C.pane (C.ray a))
      (0.001 * d y) (C.vz (C.ray a)) (C.vx (C.ray a))

end Cast

/-! ## Palette criterion -/

/-- (clock ξ, (τ,v), q). -/
abbrev Node := K × (K × K) × KV 4

/-- Evaluate at this pocket point to include time-weather. -/
def starPoint (b : Ann K) (q : KV 4) (τ : K) : KV 4 :=
  slide (τ / (b.red*b.pocketUnit)) 0 q

namespace Node

def pocket (n : Node) : KV 4 := n.2.2

def starPoint (b : Ann K) (n : Node) : KV 4 :=
  Fan.starPoint b n.pocket n.2.1.1

def sky (n : Node) (ζ : K) : Fin 3 → K := ![n.2.1.1, ζ, n.2.1.2]

def pass (l : Lamp) (b : Ann K) (n : Node) : K :=
  n.1 - l.χ (n.starPoint b)

/-- Deck adjustment by u in ξ, v in angle. -/
def deck (b : Ann K) (n : Node) (u v : K) : Node :=
  (n.1 + u, n.2.1, n.pocket + Pi.single 3 (b.a * v))

def ball [Request] [Design] [Forecast] (y : Slip) (n : Node) : Set Node :=
  disc (width y) n.1 ×ˢ
    (disc (Fan.time y) n.2.1 ×ˢ
      box ![Fan.time y, Fan.time y, 2*d y + width y, d y + width y] n.pocket)

end Node

/-- Fields taking a passive clock offset, sky parameters (τ,ζ,v), and a Cartesian point. -/
abbrev CoatField := K → (Fin 3 → K) → KV 4 → KC

/-- Axial color, taking a node. -/
def color (l : Lamp) (b : Ann K) (f : CoatField) (ℓ : K) (n : Node) : KC :=
  fourierCoeffZ
    (fun u => f (n.pass l b) (n.sky (2*K.pi*u)) (b.pocketChart n.pocket)) ℓ

namespace Cast

variable (C : Cast) (b : Ann K)

/-- Envelope (on the sheet of the ray). -/
def strip (f : CoatField) (a : C.Label) (n : Node) : KC :=
  KC.wave (- (C.phase a).value C.lamp (C.pane (C.ray a)) n.1 (n.starPoint b)) *
    color C.lamp b f (C.ax a) n

end Cast

variable [Request] [Design] [Forecast]

namespace Cast

variable (C : Cast) (y : Slip) (b : Ann K)

/-- Signed depth slope in the leading-order formulas. -/
def cross (r : C.Ray) (p : KV 4) : K :=
  C.sign r * ((C.pane r).α * C.vx r - 2*(C.pane r).κ*p 3)

/-- Signed transverse intercept. -/
def offset (r : C.Ray) (p : KV 4) : K :=
  p 2 - C.vx r * p 3 - C.bias r

/-- Ray occupancy at entrance. Use on a suitable deck. -/
structure Lives (r : C.Ray) (ξ : K) (q : KV 4) : Prop where
  window : q ∈ Glass.window (d y) (C.eye r)
  slot (ε : ℝ) : 0.81 < ε → |ξ - C.slot r| ≤ K.real ε * pulse y
  cross : 0 ≤ C.cross r ((C.pane r).back q)
  offset : Price (pinch y) (C.offset r ((C.pane r).back q))

/-- Color restriction, on a band in pocket coordinates. -/
structure Coat (band : Set (KV 4)) (f : CoatField) : Prop where
  period {q} : q ∈ band → ∀ a t, ∀ {u}, IntK u →
    f (t + u) a (b.pocketChart q) = f t a (b.pocketChart q)
  turn {q} : q ∈ band → ∀ a t, ∀ {ζ}, Turn ζ →
    f t (a + Pi.single 1 ζ) (b.pocketChart q) = f t a (b.pocketChart q)
  outer {q} : q ∈ band → ¬ y.nextDial.Ap b 540 (q 3) → ∀ a t t',
    f t a (b.pocketChart q) = f t' a (b.pocketChart q)

  hol_empty {n : Node} : n.pocket ∈ band → Hol (color C.lamp b f 0) (n.ball y)
  incident {n : Node} {ℓ : K} : n.pocket ∈ band → IntK ℓ → ℓ ≠ 0 →
    color C.lamp b f ℓ n ≠ 0 →
    ∃ a, C.ax a = ℓ ∧ C.len a ≤ 1 ∧
      ∃ u v, IntK u ∧ Turn v ∧
        C.Lives y (C.ray a) (n.deck b u v).1 (n.deck b u v).pocket
  hol_strip {n : Node} {a} : n.pocket ∈ band →
    C.ax a ≠ 0 → C.len a ≤ 1 → C.Lives y (C.ray a) n.1 n.pocket →
    Hol (C.strip b f a) (n.ball y)

end Cast

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan
