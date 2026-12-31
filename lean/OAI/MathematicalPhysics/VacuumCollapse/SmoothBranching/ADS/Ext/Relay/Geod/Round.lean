module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK

/-!
# Round limit and its accuracy

Here is the API for geodesics of the exterior metric near r = 3. This is
a perturbative calculation, uniform for certain non-Kerr errors spiking
near the equator. It is used in the relay geometry as in ADS rgeo about the
arch ("Shooting with clearance"), the glider arc computation ("Screen
variations"), and the later calculations with the nearly-round rays and
the torques.

* Coordinates: BL time and Cartesian position with the BL radius.
* `T`: BL time divided by √27.
* `s`: scale for radial excursions (spin = √3 s / 2).
* `m`: small parameter with s about m¹⁰⁰⁰, for convenient powers.
* Affine time is normally normalized to have initial T derivative 1.
  Either sign of elapsed time is allowed.
* `z`: position + momentum (negative metric dual of velocity).
* `n`: spherical position in a corotating frame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Round

open Ultra Set ZoomCalc DSL AxK
open ZoomCalc.Cart (size)
open scoped Matrix

set_option genSizeOf false
set_option genInjectivity false

section
variable [Zoom]

/-! ## Coordinates -/

def T (x : K4) : K :=
  x 0 / K.sqrt 27

def R (s : K) (x : K4) : K :=
  (srad x - 3) / s

/-- Rotation in space. -/
def turn (θ : K) (v : KV 3) : KV 3 :=
  ksp (rot θ (ktx 0 v))

def axial (v : KV 3) : KV 3 :=
  vec3 (-v 1) (v 0) 0

def n (s : K) (x : K4) : KV 3 :=
  turn (-s/3 * T x) (sdir x)

/-- Explicit differential. -/
def dn (s : K) (x v : K4) : KV 3 :=
  (srad x)⁻¹ • (turn (-s/3 * T x) (ksp v) - (dr x ⬝ᵥ v) • n s x) -
    (s/3 * T v) • axial (n s x)

/-- Scaled radial velocity. -/
def V (s : K) (g : Background K) (z : Phase K) : K :=
  (dr z.1 ⬝ᵥ vel g z) / s

/-- Angular velocity. -/
def W (s : K) (g : Background K) (z : Phase K) : KV 3 :=
  dn s z.1 (vel g z)

def pace (g : Background K) (z : Phase K) : K :=
  T (vel g z)

/-- Unit angular tangent (for positive T). -/
def front (s : K) (g : Background K) (z : Phase K) : KV 3 :=
  let w := W s g z
  (K.sqrt (w ⬝ᵥ w))⁻¹ • w

/-- n × front -/
def side (s : K) (g : Background K) (z : Phase K) : KV 3 :=
  let a := n s z.1
  let b := front s g z
  vec3 (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2) (a 0 * b 1 - a 1 * b 0)

def pitch (s : K) (g : Background K) (z : Phase K) : K :=
  -(axial (n s z.1) ⬝ᵥ front s g z)

def cosh (t : K) : K := (K.exp t + K.exp (-t))/2

def sinh (t : K) : K := (K.exp t - K.exp (-t))/2

def trialR (s : K) (g : Background K) (z : Phase K) (t : K) : K :=
  let c := pitch s g z
  c + (R s z.1 - c) * cosh t + V s g z * sinh t

def trialN (s : K) (g : Background K) (z : Phase K) (t : K) : KV 3 :=
  K.cos t • n s z.1 + K.sin t • front s g z

/-- Elapsed T along actual trajectory. The approximation for angular
variables is especially sharp if expressed in terms of τ. -/
def tau (g : Background K) (z : Phase K) (t : K) : K :=
  T (sail g z t).1 - T z.1

def errR (s : K) (g : Background K) (z : Phase K) (t : K) : K :=
  R s (sail g z t).1 - trialR s g z (tau g z t)

def errN (s : K) (g : Background K) (z : Phase K) (t : K) : KV 3 :=
  n s (sail g z t).1 - trialN s g z (tau g z t)

/-- Trial radial excursion also in the simpler approximation without
corotation (hence a slightly different pitch here). -/
def fixedR (s : K) (g : Background K) (z : Phase K) (t : K) : K :=
  let c := pitch 0 g z
  c + (R s z.1 - c) * cosh t + V s g z * sinh t

def errFixedR (s : K) (g : Background K) (z : Phase K) (t : K) : K :=
  R s (sail g z t).1 - fixedR s g z t

def errFixedN (g : Background K) (z : Phase K) (t : K) : KV 3 :=
  sdir (sail g z t).1 - trialN 0 g z t

def spin (s : K) : K := K.sqrt 3 * s / 2

/-! ## Profile -/

def band : Set K4 := {x | |srad x - 3| ≤ 0.01}

def clear (s : K) (x : K4) : Prop :=
  0.001 ≤ |R s x - 0.005| ∨ 0.09 ≤ |x 3|

/-- Core launch away: quantitatively clear. -/
def good (s : K) (x : K4) : Prop :=
  0.002 ≤ |R s x - 0.005| ∨ 0.1 ≤ |x 3|

/-- Profile used by the low motion calculation.
E measures a small loss in first derivatives away from singularities. -/
structure Profile (m s E : K) (g : Background K) : Prop where
  m_pos : 0 < m
  s_lo : m^1000 ≤ s
  s_hi : s ≤ m^999
  loss_lo : m ≤ E
  loss_hi : E ≤ 1
  breathes : Breathes g band
  symm (x) : x ∈ band → (g x).IsSymm
  /-- Can take three jets, to also have crude Lipschitz control on Hessian. -/
  spike (x : K4) (hx : x ∈ band) (j) : j ≤ 3 → ∀ v, size v ≤ 1 →
    size (iterZ j (g - KerrK.bl (spin s)) x v) ≤
      10 * m^1999 / (m^1001 + |x 3|)^j
  away (x : K4) (hx : x ∈ band) (hg : clear s x) :
    (∀ v, size v ≤ 1 → size (iterZ 1 (g - KerrK.bl (spin s)) x v) ≤ s * E) ∧
    (∀ v, size v ≤ 1 → size (iterZ 2 (g - KerrK.bl (spin s)) x v) ≤ 1)
  polar (x : K4) (hx : x ∈ band) (j) :
    0.09 ≤ |x 3| → j ≤ 2 → ∀ v, size v ≤ 1 →
      size (iterZ j (g - KerrK.bl (spin s)) x v) ≤ s^2

/-- Seeds are normalized. Velocities in affine time. -/
structure Seed (s : K) (g : Background K) (z : Phase K) : Prop where
  pace : Round.pace g z = 1
  null : energy g z = 0
  rad : |R s z.1| ≤ 30
  vel : |V s g z| ≤ 30
  pitch : |Round.pitch s g z| ≤ 0.9
  good : good s z.1

def polarRun (g : Background K) (z : Phase K) (t : K) : Prop :=
  ∀ u ∈ uIcc 0 t, 0.1 ≤ |(sail g z u).1 3|

/-! ## Flow budgets and scaling -/

def scale (lam : K) : Scale := ⟨1,|lam|⟩

/-- Multiply momenta and leave position fixed. -/
def rescale (lam : K) (z : Phase K) : Phase K :=
  (z.1, lam • z.2)

structure Fuel (g : Background K) (z : Phase K) (t : K) (B r : K) : Prop where
  /-- Exact homogeneity. -/
  scale (lam) : lam ≠ 0 →
    sail g (rescale lam z) (t / lam) = rescale lam (sail g z t)
  reach (lam) : lam ≠ 0 → Reaches g (rescale lam z) (t / lam)
  tank (lam) : lam ≠ 0 →
    ∃ L : K → K, Tank (Round.scale lam) B r L g
      (track g (rescale lam z) (t / lam)) (t / lam) ∧ PrefixBudget B L
  safe (lam) : lam ≠ 0 →
    ∃ h, Safe h (Round.scale lam) g (rescale lam z) (t / lam)
  /-- Also with a particular fee, provided metric and radius allow. -/
  paid (lam) (h : ℝ) : lam ≠ 0 → (Round.scale lam).Pays h → 0 ≤ h → Low h r →
    (∀ u ∈ uIcc 0 t, Hol g (disc h (sail g z u).1)) →
      Safe h (Round.scale lam) g (rescale lam z) (t / lam)
  unitReach : Reaches g z t
  unitSafe : ∃ h, Safe h (Round.scale 1) g z t

/-! ## Base trajectory estimates -/

/-- Norm bounds through one ordinary derivative in time. -/
def C1 {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (f : K → A) (t b : K) : Prop :=
  size (f t) ≤ b ∧ size (difZ f t 1) ≤ b

/-- Second derivative in time. -/
def sec {A : Type} [AddCommGroup A] [Module K A] [Prices A] (f : K → A) (t : K) : A :=
  difZ (fun u => difZ f u 1) t 1

/-- Elementary properties at an endpoint. -/
structure Frame (s : K) (g : Background K) (z : Phase K) : Prop where
  hol_g : HolAt g z.1
  regular : (g z.1).det ≠ 0
  symm : (g z.1).IsSymm
  hol_n : HolAt (n s) z.1
  dn_eq : difZ (n s) z.1 = dn s z.1
  null : energy g z = 0
  speed : 0.99 ≤ K.sqrt (W s g z ⬝ᵥ W s g z)
  pace : Round.pace g z ∈ Icc 0.99 1.01
  band : |srad z.1 - 3| ≤ 0.001
  bounds : size z.2 ≤ 10 ∧ size (vel g z) ≤ 10
  hol : HolAt (vel g) z ∧ HolAt (V s g) z ∧ HolAt (W s g) z ∧ HolAt (front s g) z
  nf : n s z.1 ⬝ᵥ front s g z = 0
  nn : n s z.1 ⬝ᵥ n s z.1 = 1
  ff : front s g z ⬝ᵥ front s g z = 1

/-- First expansion. -/
structure Reading (C m s E : K) (g : Background K) (z : Phase K)
    (t : K) : Prop where
  frame : Frame s g (sail g z t)
  wide : HolAt (endpoint g) (z,t)
  tau_err : C1 (fun u => tau g z u - u) t (C*s)
  tau_rate : |pace g (sail g z t) - (srad z.1 / srad (sail g z t).1)^2| ≤ m^1990
  rad : C1 (errR s g z) t (m^993)
  ang : C1 (errN s g z) t (m^1990)
  tau_sec : |sec (tau g z) t| ≤ m^993
  ang_sec : size (sec (errN s g z) t) ≤ m^993
  rad_sec_crude : |sec (errR s g z) t| ≤ 1 / m^5
  rad_sec : clear s (sail g z t).1 → |sec (errR s g z) t| ≤ C*E
  jerk : polarRun g z t →
    |difZ (sec (fun u => R s (sail g z u).1)) t 1| ≤ C ∧
    size (difZ (sec (fun u => n s (sail g z u).1)) t 1) ≤ C
  polar : polarRun g z t →
    C1 (errR s g z) t (C*s) ∧ C1 (errN s g z) t (C*s^2) ∧
    |sec (tau g z) t| ≤ C*s ∧
    |sec (errR s g z) t| ≤ C*s ∧
    size (sec (errN s g z) t) ≤ C*s^2
  fixed : polarRun g z t →
    C1 (errFixedR s g z) t (C*s) ∧ C1 (errFixedN g z) t (C*s)
  fixed2 : polarRun g z t →
    |sec (errFixedR s g z) t| ≤ C*s ∧ size (sec (errFixedN g z) t) ≤ C*s

/-! ## First variation of the round approximation -/

structure Varies (s : K) (g : Background K) (z w : Phase K) (D : K) : Prop where
  pace : difZ (Round.pace g) z w = 0
  null : difZ (energy g) z w = 0
  rad : |(dr z.1 ⬝ᵥ w.1) / s| ≤ D
  vel : |difZ (V s g) z w| ≤ D

/-- Variation w.r.t. launch phase in direction w. -/
def var {A : Type} [AddCommGroup A] [Module K A] [Prices A] (f : Phase K → K → A)
    (z w : Phase K) (t : K) : A :=
  difZ (fun x => f x t) z w

/-- Endpoint criterion making the large curvature encountered near the equator
less relevant to terminal angular position. -/
def land (m : K) (g : Background K) (z : Phase K) (t : K) : Prop :=
  0.1 ≤ |z.1 3| ∧
  ∀ u ∈ uIcc 0 t, |t-u| ≤ 1000 * (m^1001 + |(sail g z u).1 3|)

structure Response (C m s : K) (g : Background K) (z w : Phase K) (D t : K) : Prop where
  small : size w ≤ m^9 * D →
    C1 (var (tau g) z w) t (C*s*D) ∧
    C1 (var (errN s g) z w) t (m^1001*D) ∧
    C1 (var (errR s g) z w) t (m*D)
  land : land m g z t → size w ≤ m^9 * D →
    size (var (errN s g) z w t) ≤ m^1990*D
  polar : polarRun g z t → size w ≤ D →
    C1 (var (tau g) z w) t (C*s*D) ∧
    C1 (var (errN s g) z w) t (C*s^2*D) ∧
    C1 (var (errR s g) z w) t (C*s*D) ∧
    |sec (var (tau g) z w) t| ≤ C*s*D ∧
    size (sec (var (errN s g) z w) t) ≤ C*s^2*D ∧
    |sec (var (errR s g) z w) t| ≤ C*s*D
  fixed : polarRun g z t → size w ≤ D →
    C1 (var (errFixedR s g) z w) t (C*s*D) ∧ C1 (var (errFixedN g) z w) t (C*s*D)

/-! ## Lipschitz estimates including changes of metric -/

/-- A ray with its velocity as functions of both launch and time. -/
def record (g : Background K) (b : Data) : Phase K × K4 :=
  (endpoint g b, vel g (endpoint g b))

def jetClose (g f : Background K) (e : K) : Prop :=
  ∀ x ∈ band, ∀ j ≤ 2, ∀ v, size v ≤ 1 → size (iterZ j (g-f) x v) ≤ e

/-- Small perturbation estimates including derivatives (normalized times). -/
structure Near (C m : K) (g f : Background K) (b a : Data) (e : K) : Prop where
  traj : size (record g b - record f a) ≤ C*e
  diff (w) : size (difZ (record g) b w - difZ (record f) a w) ≤
    e * size w / m^2000

/-- Chart also regular in a full neighborhood of a seed, including
off-cone. -/
structure Halo (C m : K) (g : Background K) (b : Data) : Prop where
  safe : ∃ h, Safe h (scale 1) g b.1 b.2
  hol : HolAt (record g) b
  diff (w) : size (difZ (record g) b w) ≤ C * size w
  hess : ∀ v, size v ≤ 1 → size (iterZ 2 (record g) b v) ≤ 1 / m^2000
  third : ∀ B : K, 1 ≤ B →
    (∀ u ∈ uIcc 0 b.2, ∀ v, size v ≤ 1 → size (iterZ 4 g (sail g b.1 u).1 v) ≤ B) →
    ∀ v, size v ≤ 1 → size (iterZ 3 (record g) b v) ≤ B / m^10000

/-! ## Screen approximation -/

/-- Simple coordinates of a variation in the screen; used at normalized,
positive-time tangent. -/
def coords (s : K) (g : Background K) (z : Phase K) (w : K4) : Vec2 K :=
  let Rw := dr z.1 ⬝ᵥ (w - (T w / pace g z) • vel g z)
  ![Rw / K.sqrt 3, side s g z ⬝ᵥ dn s z.1 w]

/-- Representative of screen coordinates. Take radial and transverse
displacements, then correct in the forward angular direction. -/
def axes (s : K) (g : Background K) (z : Phase K) (v : Vec2 K) : K4 :=
  let fiber := fun e => ktx 0 (srad z.1 • turn (s/3 * T z.1) e)
  let a := (K.sqrt 3 * v 0) • dr z.1 + v 1 • fiber (side s g z)
  let b := fiber (front s g z)
  a - ((z.2 ⬝ᵥ a) / (z.2 ⬝ᵥ b)) • b

/-- Screening a shaft. The argument z is the *normalized* launch
and lam the multiplier giving the shaft's launch momentum. -/
def screen (s : K) (a : Shaft) (z : Phase K) (lam : K) : Screen where
  toShaft := a
  time t := t / lam
  embed p :=
    let w := sail a.d.g z p.1
    w.1 + axes s a.d.g w p.2
  weight _ := 1/9
  factor := 1/9 / lam

/-- Round Jacobi solution. -/
def osc (x v : Vec2 K) (t : K) : Vec2 K :=
  ![x 0 * cosh t + v 0 * sinh t, x 1 * K.cos t + v 1 * K.sin t]

/-- C¹ approximation for a column. -/
def follows (t e : K) (x : K → Vec2 K) : Prop :=
  C1 (fun u => x u - osc (x 0) (difZ x 0 1) u) t
    (e * max (size (x 0)) (size (difZ x 0 1)))

/-- Approximation of the screen coefficients and columns used
in torque calculations. -/
structure Angle (s : K) (g : Background K) (o : Screen) (z : Phase K)
    (t e : K) : Prop where
  carries : o.carries (uIcc 0 t)
  project : NearZ t {u | ∀ w, (sail g z u).2 ⬝ᵥ w = 0 →
    o.project u w = coords s g (sail g z u) w}
  /-- For differentiating coordinates of specific columns. -/
  columns : NearZ t {u |
    o.xu u = coords s g (sail g z u) (o.U (o.time u)).1 ∧
    o.xn u = coords s g (sail g z u) (o.N (o.time u)).1 ∧
    o.xv u = coords s g (sail g z u) (o.V (o.time u)).1}
  metric : size (o.A t - 1) ≤ e
  rate : size (difZ o.A t 1) ≤ e
  cross : size (o.D t) ≤ e
  u : follows t e o.xu
  n : follows t e o.xn
  v : follows t e o.xv

  /-- A bound sufficient to estimate v'(0) from screen data for u and
  a chosen Gram rate. (For sharper values the exact torque identities
  can be used.) -/
  init (D : K) : 1 ≤ D →
    size (o.xu 0) ≤ D → size (difZ o.xu 0 1) ≤ D → size (o.xv 0) ≤ D →
    |o.time 1 * difZ o.G 0 1 1 1| ≤ D →
    |(o.leaf 0).det| * size (difZ o.xv 0 1) ≤ 1000 * D^3

/-! ## Main assertion -/

/-- Schwarzschild reference and inverse. -/
def schwarz (x : K4) : Mat4 K :=
  1 + (2/(srad x-2)) • KerrK.square (dr x) -
    (2-2/srad x) • KerrK.square dt

def schwarzInv (x : K4) : Mat4 K :=
  1 - (2/srad x) • KerrK.square (dr x) -
    (2+2/(srad x-2)) • KerrK.square dt

/-- Some estimates on the metric itself. -/
structure Slate (C m s : K) (g : Background K) (x : K4) : Prop where
  det : |(g x).det + 1| ≤ 0.1
  norm : size (g x) ≤ 5
  inv : size (g x)⁻¹ ≤ 5
  close : size (g x - schwarz x) ≤ 100*s
  close_inv : size ((g x)⁻¹ - schwarzInv x) ≤ 100*s
  diff (v) : size v ≤ 1 → size (difZ g x v) ≤ C
  close_diff (v) : size v ≤ 1 → size (difZ g x v - difZ schwarz x v) ≤ m^997
  polar : 0.09 ≤ |x 3| → ∀ v, size v ≤ 1 →
    size (difZ g x v - difZ schwarz x v) ≤ C*s
  hess : clear s x → ∀ v, size v ≤ 1 →
    size (iterZ 2 g x v) ≤ C
  higher (j) : 2 ≤ j → j ≤ 3 → ∀ v, size v ≤ 1 →
    size (iterZ j g x v) ≤ 1 / m^1010
  offradial (w) : size w ≤ 1 → dr x ⬝ᵥ w = 0 →
    |bil (g x) (dr x) w| ≤ m^1998

/-- Service available from a profile. -/
structure Service (C m s E : K) (g : Background K) : Prop where
  slate : ∀ x ∈ band, Slate C m s g x
  fuel {z t} : Seed s g z → |t| ≤ 4 →
    Fuel g z t C (1e-5 * s) ∧
    (polarRun g z t → Fuel g z t C 1e-5)
  read {z t} : Seed s g z → |t| ≤ 4 → Reading C m s E g z t
  respond {z t w D} : Seed s g z → |t| ≤ 4 → Varies s g z w D →
    Response C m s g z w D t
  halo {z t b} : Seed s g z → |t| ≤ 4 → size (b - (z,t)) ≤ m^2000 →
    Halo C m g b
  near {z t f b a e} : Profile m s E f → e ≤ m^2000 → jetClose g f e →
    Seed s g z → |t| ≤ 4 → size (b - (z,t)) ≤ m^2000 → size (b - a) ≤ e →
    Near C m g f b a e ∧ Halo C m f a
  along {z t f a e} : Profile m s E f → e ≤ m^2000 → Seed s g z → |t| ≤ 4 →
    (∀ u ∈ uIcc 0 t, ∀ j ≤ 1, ∀ v, size v ≤ 1 →
      size (iterZ j (g-f) (sail g z u).1 v) ≤ e) →
    size ((z,t) - a) ≤ e →
    size (record g (z,t) - record f a) ≤ C*e
  angle {z t lam} {a : Shaft} {h : ℝ} {k : Scale} :
    Seed s g z → |t| ≤ 4 →
    a.d.g = g → lam ≠ 0 → a.d.start a.ℓ (a.d.j a.ℓ) = rescale lam z →
    a.Ready h k (t/lam) →
    let o := screen s a z lam
    Angle s g o z t (m^994) ∧
    (polarRun g z t → Angle s g o z t (C*s))

end

structure Offer (C d : ℝ) : Prop where
  one_le : 1 ≤ C
  pos : 0 < d
  service : ∀ [Zoom] {m s E : K} {g}, m ≤ K.real d → Profile m s E g →
    Service (K.real C) m s E g

end Round

open DSL ZoomCalc

class RoundTheory : Prop where
  offer : ∃ C d : ℝ, Round.Offer C d
  /-- Scaling also for rays without the seed normalization. -/
  rescale :
    ∀ [Zoom] {g : Background K} {z : Phase K} {t lam : K},
      Reaches g z t → lam ≠ 0 →
      sail g (Round.rescale lam z) (t / lam) = Round.rescale lam (sail g z t)
  /-- Restart along a trajectory known to reach both times. -/
  restart :
    ∀ [Zoom] {g : Background K} {z : Phase K} {t u : K},
      Reaches g z t → Reaches g z u →
      sail g (sail g z t) (u-t) = sail g z u

namespace Round
export RoundTheory (offer)
end Round
namespace Reaches
export RoundTheory (rescale restart)
end Reaches

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod
