module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonKVec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSolveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Rays for private disks

Background: ADS `tprivate`. Use normalized belt coordinates `U=(T,Z,X,Y)`
at a chosen heading. The metric in these coordinates, after scaling,
is very close to Minkowski in C¹. In an outer pencil we even have C².
For inner pencils we use existence, on corridors, of an eikonal gauge:
a small gradient correction to the flat optical covector making its
Hamiltonian residual small through two derivatives.
In particular this controls the dangerous transverse tidal effect.

This file sets the hypotheses for shooting a pencil, in the zoom field K.
The estimates are quantitative: the small parameter ε needn't itself be
infinitesimal, just less than a sufficiently small standard constant. This
is useful for late steps.

Labels are `a=(t,z,y,σ)`. Rays start at `(t,z,0,y)`; `σ` is affine time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc
open ZoomCalc.Cart (size)
open scoped Matrix

/-- Dimensionless mount settings: inner or outer, ring radius, pitch. -/
structure Mount (A : Type) where
  inner : Bool
  ℓ : A
  b : A

abbrev Space (A : Type) := Fin 4 → A
abbrev Square (A : Type) := Matrix (Fin 4) (Fin 4) A
abbrev Metric (A : Type) := Space A → Square A

variable [Zoom]

structure Mount.Renders (m : Mount K) (M : Hy (Mount ℝ)) : Prop where
  inner : Ev (M.inner = m.inner)
  ℓ : Reads m.ℓ M.ℓ
  b : Reads m.b M.b

/-- Working smallness, apart from the standard threshold. -/
structure Mount.Ready (m : Mount K) (w : ℝ) (ε : K) : Prop where
  b : m.b ∈ Set.Icc (-0.08) (-0.07)
  nonneg : 0 ≤ w
  pos : 0 < ε
  small : ε ≤ m.ℓ
  radius : m.ℓ ≤ 0.001
  low : Low w ε

/-! ## Coordinates -/

/-- Partial derivative. -/
def pd {A : Type} [Sub A] [SMul K A] [Prices A]
    (i : Fin 4) (f : Space K → A) (x : Space K) : A :=
  difZ f x (Pi.single i 1)

def grad (f : Space K → K) (x : Space K) : Space K := fun i => pd i f x

def jac (f : Space K → Space K) (x : Space K) : Square K :=
  Matrix.of fun i j => pd j f x i

def mer (U : Space K) : K := K.sqrt (U 2 ^ 2 + U 3 ^ 2)

def shift (t z : K) : Space K := ![t, z, 0, 0]

def setTime (a : Space K) (s : K) : Space K := ![a 0, a 1, a 2, s]

/-- Launch position. -/
def launch (a : Space K) : Space K := ![a 0, a 1, 0, a 2]

/-! ## Flat comparison -/

/-- Wavefront radius at launch. -/
def radius (y : K) : K := K.sqrt (1000 ^ 2 + y ^ 2)

namespace Mount
variable (m : Mount K)

/-- Flat meridional speed. -/
def speed : K := K.sqrt (1 - m.b ^ 2)

/-- Flat optical value. -/
def phase (U : Space K) : K :=
  U 0 - m.b * U 1 - m.speed * K.sqrt ((1000 + U 2)^2 + U 3 ^ 2)

/-- Flat optical covector. -/
def pole (U : Space K) : Space K :=
  let r := K.sqrt ((1000 + U 2)^2 + U 3 ^ 2)
  ![1, -m.b, -m.speed * (1000 + U 2) / r, -m.speed * U 3 / r]

/-- Flat velocity. -/
def vel (a : Space K) : Space K :=
  let r := radius (a 2)
  ![1, m.b, m.speed * 1000 / r, m.speed * a 2 / r]

def flat (a : Space K) : Space K := launch a + a 3 • m.vel a

def flatBack (U : Space K) : Space K :=
  let y := 1000 * U 3 / (1000 + U 2)
  let s := U 2 * radius y / (m.speed * 1000)
  ![U 0 - s, U 1 - m.b * s, y, s]

/-- Label optical covector: gradient of the phase at launch. -/
def opt (a : Space K) : Space K := ![1, -m.b, -(m.vel a 3), 0]

/-! ## Footprints -/

/-- Impact bounds. -/
def Band (i o r y : K) : Prop :=
  if m.inner then |y| ≤ i * m.ℓ else -y ∈ Set.Icc (o * m.ℓ) r

/-- Where we will use the rays in labels. -/
def Line (a : Space K) : Prop :=
  m.Band 0.558 1.59 0.82 (a 2) ∧ |a 3| ≤ 2.1

/-- Part of the scene covered by those lines. -/
def Scene (U : Space K) : Prop :=
  m.Band 0.554 1.6 0.815 (m.flatBack U 2) ∧ mer U ≤ 2

/-- Corridor for the inner gauge. -/
def corridor (t z : K) : Set (Space K) :=
  {U | |U 0 - t| ≤ 20 ∧ |U 1 - z| ≤ 20 ∧ |U 2| ≤ 3 ∧ |U 3| ≤ 0.59 * m.ℓ}

end Mount

/-! ## Hamilton flow -/

/-- Null Hamiltonian. Along rays velocity is `−g⁻¹ p`. -/
def ham (γ : Metric K) (U p : Space K) : K := -(p ⬝ᵥ ((γ U)⁻¹ *ᵥ p)) / 2

def field (γ : Metric K) (y : Space K × Space K) : Space K × Space K :=
  (-((γ y.1)⁻¹ *ᵥ y.2), -(grad (ham γ · y.2) y.1))

/-- Launch covector, completing `(1, -b, ⋆, -vy)` to be null
via the smaller root for its X component. -/
def Mount.momentum (m : Mount K) (γ : Metric K) (a : Space K) : Space K :=
  let q : Space K := ![1, -m.b, 0, -(m.vel a 3)]
  let W := (γ (launch a))⁻¹
  let d := W 2 2
  let w := W *ᵥ q
  let ξ := (-w 2 - K.sqrt (w 2 ^ 2 - d * (q ⬝ᵥ w))) / d
  q + Pi.single 2 ξ

/-- View a label-to-position map in phase space. -/
def lifted (γ : Metric K) (x : Space K → Space K) (a : Space K) : Space K × Space K :=
  (x a, -(γ (x a) *ᵥ pd 3 x a))

/-! ## Warmth -/

/-- Shifted Hamiltonian at the flat covector, i.e., eikonal residual. -/
def Mount.residual (m : Mount K) (γ : Metric K) (f : Space K → K) (U : Space K) : K :=
  ham γ U (m.pole U + grad f U)

/-- Eikonal gauge: small optical correction, making residual small in C². -/
structure Gauge (w : ℝ) (ε : K) (m : Mount K) (γ : Metric K)
    (S : Set (Space K)) (f : Space K → K) : Prop where
  lifts : LiftsOn f S
  hol {U} : U ∈ S → Hol f (disc w U)
  shift {U} : U ∈ S → size (grad f U) ≤ ε ^ 5500
  deriv {U} : U ∈ S → ∀ i, size (pd i (grad f) U) ≤ ε ^ 5500
  second {U} : U ∈ S → ∀ i j, size (pd i (pd j (grad f)) U) ≤ (ε ^ 4000)⁻¹
  error {U} : U ∈ S → |m.residual γ f U| ≤ ε ^ 5500
  error_deriv {U} : U ∈ S → ∀ i, |pd i (m.residual γ f) U| ≤ ε ^ 5500
  error_second {U} : U ∈ S → ∀ i j, |pd i (pd j (m.residual γ f)) U| ≤ ε ^ 5500

/-- Near-flat estimates for one snapshot. -/
structure WarmSlice (w : ℝ) (ε : K) (m : Mount K) (γ : Metric K) : Prop where
  metric {U} : mer U ≤ 3.5 → size (γ U - keta 4) ≤ ε ^ 5500
  deriv {U} : mer U ≤ 3.5 → ∀ i, size (pd i γ U) ≤ ε ^ 5500

  second {U} : mer U ≤ 3.5 → ∀ i j, size (pd i (pd j γ) U) ≤ (ε ^ 4000)⁻¹
  outer {U} : m.inner = false → mer U ≤ 3.5 → 1.3 * m.ℓ ≤ |U 3| →
    ∀ i j, size (pd i (pd j γ) U) ≤ ε ^ 5500
  inner : m.inner = true → ∀ t z, ∃ f, Gauge w ε m γ (m.corridor t z) f

variable {ρ : Type}
local notation "V" => (ρ → K)

/-- Estimates for a family. -/
structure WarmBounds (w : ℝ) (ε : K) (m : Mount K) (γ : V → Metric K) : Prop where
  ready : m.Ready w ε
  slice (v) : WarmSlice w ε m (γ v)
  rate {U} : mer U ≤ 3.5 → ∀ v h, Price 0 h → Price 0 (difZ (γ · U) v h)
  rate_deriv {U} : mer U ≤ 3.5 → ∀ i v h, Price 0 h →
    Price 0 (difZ (fun p => pd i (γ p) U) v h)

/-- Warmth for beam geometry, for a family with spectators. -/
structure Warm (w : ℝ) (ε : K) (m : Mount K) (γ : V → Metric K) : Prop
    extends WarmBounds w ε m γ where
  symm {U} : mer U ≤ 3.5 → ∀ v, (γ v U).IsSymm
  lifts : Lifts (Function.uncurry γ)
  hol {U} : mer U ≤ 3.5 → ∀ v, Hol (Function.uncurry γ) (disc w (v,U))

/-! ## Shooting criteria -/

/-- Ray properties at a label: exact Hamilton flow through the prefix,
duality and propagation estimates.

The bound `mer ≤ 2.8` will also hold on the whole prefix when shooting
through a line, since the same property is available at those labels.
-/
structure Ray (ε : K) (m : Mount K) (γ : Metric K)
    (x : Space K → Space K) (a : Space K) : Prop where
  launch_eq : lifted γ x (setTime a 0) = (launch a, m.momentum γ a)
  flow : FlowZ (fun _ => field γ)
    (fun s => lifted γ x (setTime a s)) (Set.uIcc 0 (a 3))
  dual (i) : pd 3 x a ⬝ᵥ (γ (x a) *ᵥ pd i x a) = -m.opt a i
  bound : mer (x a) ≤ 2.8
  near : size (x a - m.flat a) ≤ ε ^ 100
  near_pd (i) : size (pd i x a - pd i m.flat a) ≤ ε ^ 100
  near_vel : size (pd 3 x a - m.vel a) ≤ ε ^ 100
  near_pd_vel (i) : size (pd i (pd 3 x) a - pd i m.vel a) ≤ ε ^ 100

/-! ## Auxiliary shooting contract

Shoot a little beyond the lines. To realize a family of shots in
a chamber, we just need a renderer of these positions on the declared region.
-/

def Mount.range (m : Mount K) : Set (Space K) :=
  {a | m.Band 0.57 1.5 0.9 (a 2) ∧ |a 3| ≤ 2.2}

/-- Solver in K, real procedure (with a rendering scale input),
and smallness threshold. -/
structure Shooter where
  sim [Zoom] : Mount K → Metric K → Space K → Space K
  real : ℝ → Mount ℝ → Metric ℝ → Space ℝ → Space ℝ
  cut : ℝ

/-- Realization test at width w. -/
structure Shoot (d : Shooter) (w : ℝ) (ε : K) (m : Mount K) (γ : V → Metric K) : Prop where
  ray (v) {a} : a ∈ m.range → Ray ε m (γ v) (d.sim m (γ v)) a
  lifts : LiftsOn (fun z : V × Space K => d.sim m (γ z.1) z.2) {z | z.2 ∈ m.range}
  hol (v) {a} : a ∈ m.range →
    Hol (fun z => d.sim m (γ z.1) z.2) (disc (10 ^ 20 * w) (v,a))
  rate (v) {a h} : a ∈ m.range → Price 0 h →
    Price 0 (difZ (fun z => d.sim m (γ z.1) z.2) (v,a) h)
  render (v) {τ : K} (tiny : High (10 ^ 20 * w) τ) (pos : 0 < τ)
    {T : Hy ℝ} {M : Hy (Mount ℝ)} {G : Hy (Metric ℝ)} :
    Reads τ T → m.Renders M → Models (γ v) G →
      ModelsOn (d.sim m (γ v)) (d.real T M G) m.range

def Shooter.Sound (d : Shooter) : Prop :=
  0 < d.cut ∧ ∀ [Zoom] {ρ : Type} [Finite ρ] {w ε} {m : Mount K} {γ : (ρ → K) → Metric K},
    Warm w ε m γ → ε ≤ K.real d.cut → Shoot d w ε m γ

class Helm : Prop where
  shoot : ∃ d : Shooter, d.Sound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow
