module

public import OAI.MathematicalPhysics.NewtonianGravity.AngularDefs
public import OAI.MathematicalPhysics.NewtonianGravity.RegDefs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Kepler

variable {d : ℕ}

open scoped RealInnerProductSpace

def energy (k : ℝ) (q p : V d) : ℝ := ‖p‖ ^ 2 / 2 - k / ‖q‖

def force (k : ℝ) (q : V d) : V d := (-k / ‖q‖ ^ 3) • q

def vec (k : ℝ) (x : V d × V d) : V d × V d := (x.2, force k x.1)

/-- Eccentricity vector. -/
def ecc (k : ℝ) (q p : V d) : V d :=
  k⁻¹ • ((‖p‖ ^ 2 - k / ‖q‖) • q - ⟪q, p⟫ • p)

def axis (k : ℝ) (q p : V d) : V d :=
  - (‖ecc k q p‖⁻¹ • ecc k q p)

def action (k e : ℝ) : ℝ := k / Real.sqrt (-2 * e)

def freq (k e : ℝ) : ℝ := Real.sqrt (-2 * e) ^ 3 / k

def period (k e : ℝ) : ℝ := 2 * Real.pi / freq k e

/-! ## Orbit formulas -/

def gamma (k e : ℝ) (l : V d) : ℝ :=
  Real.sqrt (1 + 2 * e * ‖l‖ ^ 2 / k ^ 2)

def peri (k e : ℝ) (l : V d) : ℝ :=
  ‖l‖ ^ 2 / (k * (1 + gamma k e l))

def apo (k e : ℝ) (l : V d) : ℝ :=
  k * (1 + gamma k e l) / (-2 * e)

/-- Valid noncircular Kepler elements. -/
structure Elem (k e : ℝ) (g l : V d) : Prop where
  k_pos : 0 < k
  unit : ‖g‖ = 1
  orth : ⟪g, l⟫ = 0
  gamma_pos : 0 < gamma k e l

@[no_expose] def C (i : ℕ) (e s : ℝ) : ℝ :=
  ∑' n : ℕ, (2 * e) ^ n * s ^ (i + 2 * n) / ((i + 2 * n).factorial : ℝ)

theorem C_eq (i : ℕ) (e s : ℝ) :
    C i e s = ∑' n : ℕ, (2 * e) ^ n * s ^ (i + 2 * n) / ((i + 2 * n).factorial : ℝ) :=
  Eq.refl _

def pos (k e : ℝ) (g l : V d) (s : ℝ) : V d :=
  (k * C 2 e s - peri k e l) • g - C 1 e s • l

def rad (k e : ℝ) (l : V d) (s : ℝ) : ℝ :=
  peri k e l + k * gamma k e l * C 2 e s

def time (k e : ℝ) (l : V d) (s : ℝ) : ℝ :=
  peri k e l * s + k * gamma k e l * C 3 e s

def dpos (k e : ℝ) (g l : V d) (s : ℝ) : V d :=
  (k * C 1 e s) • g - C 0 e s • l

def drad (k e : ℝ) (l : V d) (s : ℝ) : ℝ :=
  k * gamma k e l * C 1 e s

def vel (k e : ℝ) (g l : V d) (s : ℝ) : V d :=
  (rad k e l s)⁻¹ • dpos k e g l s

/-! ## Compactification

Stereographic coordinates with momentum as base point, `-q` the covector.
Explicitly take `(q,p)` to

`u = (‖p‖²-1, 2p)/(1+‖p‖²)`, `v = (-⟪q,p⟫, ⟪q,p⟫p - (1+‖p‖²)q / 2)`.

Then `⟪v,du⟫ = -⟪q,dp⟫`.
Contact corresponds to `u=(1,0)`. The momentum-inversion chart
is obtained by flipping the sign of coordinate 0 in both `u` and `v`.
No energy constraint here.

We use plain products for the ambient coordinates; thus the type's norm
is **not** the Euclidean norm used in the sphere constraint.
-/

/-- Ambient coordinates: `((u₀,u),(v₀,v))`. -/
abbrev Point (d : ℕ) := (ℝ × V d) × (ℝ × V d)

namespace Point

def L (x : Point d) : ℝ := Real.sqrt (x.2.1 ^ 2 + ‖x.2.2‖ ^ 2)

/-- Cotangent point, off zero section. -/
structure Valid (x : Point d) : Prop where
  unit : x.1.1 ^ 2 + ‖x.1.2‖ ^ 2 = 1
  orth : x.1.1 * x.2.1 + ⟪x.1.2, x.2.2⟫ = 0
  L_pos : 0 < x.L

def q (x : Point d) : V d := - ((1 - x.1.1) • x.2.2) - x.2.1 • x.1.2
def p (x : Point d) : V d := (1 - x.1.1)⁻¹ • x.1.2
def radius (x : Point d) : ℝ := (1 - x.1.1) * x.L
/-- Dilation moment. -/
def D (x : Point d) : ℝ := -x.2.1
def J (x : Point d) : Biv d := wedge x.1.2 x.2.2

/-- Regularized Hamiltonian, radius times (Kepler energy - e). -/
def K (x : Point d) (k e : ℝ) : ℝ := x.L - (e + 1 / 2) * x.radius - k

def momentumFlip (x : Point d) : Point d := ((-x.1.1, x.1.2), (-x.2.1, x.2.2))

/-- Canonical dilation (`q ↦ q/a`, `p ↦ a p`), for `a > 0`. -/
def dilate (a : ℝ) (x : Point d) : Point d :=
  let f := (a ^ 2 * (1 + x.1.1) + (1 - x.1.1)) / (2 * a)
  ((1 - (1 - x.1.1) / (a * f), f⁻¹ • x.1.2),
    (x.2.1, f • x.2.2 + (((1 - a ^ 2) / (2 * a)) * x.2.1) • x.1.2))

open ContinuousLinearMap Symp in
/-- Canonical form in the ambient coordinates. -/
def form (d : ℕ) : Bil (Point d) :=
  ofPairing
    ((innerSL ℝ).bilinearComp (fst ℝ ℝ (V d)) (fst ℝ ℝ (V d)) +
      (innerSL ℝ).bilinearComp (snd ℝ ℝ (V d)) (snd ℝ ℝ (V d)))

end Point

def stereo (q p : V d) : Point d :=
  let h := (1 + ‖p‖ ^ 2) / 2
  ((1 - h⁻¹, h⁻¹ • p), (-⟪q, p⟫, ⟪q, p⟫ • p - h • q))

/-- Kepler parametrization including contacts. -/
def point (k e : ℝ) (g l : V d) (s : ℝ) : Point d :=
  let r := rad k e l s
  let L := k + (e + 1 / 2) * r
  ((1 - r / L, L⁻¹ • dpos k e g l s),
    (-drad k e l s, (e - 1 / 2) • pos k e g l s + (k * gamma k e l) • g))

/-! ## Oscillator coordinates

Unlike `point` these are measured from apocenter and are periodic with period 2π.
They can be obtained by the round geodesic flow (Hamiltonian `Point.L`).
At `θ = 0`, the ordinary data are `q = r g`, `p = l/r` where
`r = L + √(L²-|l|²)`.
-/

def oscDelta (L : ℝ) (l : V d) : ℝ := Real.sqrt (L ^ 2 - ‖l‖ ^ 2)

structure OscElem (L : ℝ) (g l : V d) : Prop where
  unit : ‖g‖ = 1
  orth : ⟪g, l⟫ = 0
  lt : ‖l‖ < L

def osc (θ L : ℝ) (g l : V d) : Point d :=
  let c := Real.cos θ
  let s := Real.sin θ
  let δ := oscDelta L l
  ((-(δ * c) / L, (c / L) • l - s • g),
    (δ * s, (-(L * c)) • g - s • l))

end OAI.MathematicalPhysics.NewtonianGravity.Kepler

/-! ## Using `Point` in a regularized system -/

namespace OAI.MathematicalPhysics.NewtonianGravity.RegSys

open Kepler

variable {ι Z : Type} {d : ℕ} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable (R : RegSys ι d Z)

structure JoinDom (i : ι) (z : Z) (x : Point d) : Prop where
  valid : x.Valid
  mem : R.put i z (x.q, 0) ∈ R.dom
  separated : ∀ j, j ≠ i → R.q j (R.put i z (x.q, 0)) ≠ 0

variable [Fintype ι]

open Classical in
/-- Insert a regularized pair at `i`. -/
def join (i : ι) (z : Z) (x : Point d) : RegPoint ι Z :=
  if x.1.1 = 1 then
    R.write (some i) (R.put i z (x.momentumFlip.q, x.momentumFlip.p))
  else R.ofOrd (R.put i z (x.q, x.p))

def Kjoin (i : ι) (h : ℝ) (z : Z) (x : Point d) : ℝ :=
  x.K (R.k i) (h - R.Hrest i (R.put i z (x.q, 0)))

end OAI.MathematicalPhysics.NewtonianGravity.RegSys
