module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShadow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Planes and frames for junctions

ADS, "Local model and hypotheses"; geon paper, E2,
"A moving frame and the plane metric".

This file contains core data types and definitions shared across the
junction construction. The local algebra and its scales are those
of `ZoomCalc` (one fixed infinitesimal). The stage problem only uses
a plane on one reference glider, with arithmetic and prices
(see `J.Stage`). It is not necessary to recompute this plane as the
reference metric changes slightly during the construction of the
stationary pilot.

## The coordinate systems

* Penrose coordinates in the code have order (Y, U, x, s), where
  (x,s) are meridian coordinates: x normal toward the quiet side,
  s affine circuit parameter (period 2π).
* Unscaled moving frame: same order, `(α·Y, α²·U, α·x, s)`.
* Return coordinates with affine drift: `(t,z,α·x,s)`, suitable for
  quotienting by the lattice in `t,z,s`. The map from Penrose to return
  coordinates is `Frame.move`.
* A physical metric in the junction problem will be already given
  in glider units; in particular, in the Penrose scaling
  (`dilate` below), the oscillator parameters are limited and
  conditioned in the ordinary sense.

See `Plane`, `Drift`, `Frame`. Metric, character, site translation,
phase convention are here for shared use. The real data called
`Model` is the standard part of the plane data; the interaction
requirements are imposed on this model.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom]

abbrev X4 := Fin 4 → K
abbrev Metric := X4 → Matrix (Fin 4) (Fin 4) K

/-- Temporal and axial frequencies `(λ,Q)`. -/
abbrev Freq := K × K

/-- A Penrose label `((b,q),m)`.

* `b` is transverse momentum (dual to `Y`).
* `q` is scaled axial frequency (dual to `U`).
* `m` is angular frequency.
  When used for an oscillator basis element it is a specific
  frequency `ℓ+j` (integer `j`); on a whole field only its class
  modulo integers (the twist) matters.
-/
abbrev Label := (K × K) × K

abbrev Label.b (l : Label) := l.1.1
abbrev Label.q (l : Label) := l.1.2
abbrev Label.ell (l : Label) := l.2
abbrev Label.pitch (l : Label) := l.b / l.q

/-- Weights in the Penrose dilation. -/
def dilWeight (α : K) : X4 := ![α, α ^ 2, α, 1]

def dil (α : K) (u : X4) : X4 := fun i => dilWeight α i * u i

/-- Pull a metric back to Penrose coordinates and divide by `α²`. -/
def dilate (α : K) (g : Metric) : Metric :=
  fun u => Matrix.of fun i j =>
    (dilWeight α i * dilWeight α j / α ^ 2) * g (dil α u) i j

/-- Reversal in moving, Penrose or return coordinates. -/
def rev (u : X4) : X4 := ![-u 0, -u 1, u 2, -u 3]

/-- Plane data in the field `K`. The functions depend on the affine
circuit parameter. Here `ξ` denotes the periodic forced center
(`X_c` in the manuscript), `ρ` the Floquet width.
See `Plane.Valid`. -/
structure Plane where
  A : K → K
  B : K → K
  C : K → K
  ρ : K → K
  ξ : K → K

namespace Plane

variable (p : Plane)

def metric : Metric := fun u =>
  let x := u 2
  let s := u 3
  !![p.A s ^ 2, 0, 0, p.B s * x;
     0, 0, 0, 1;
     0, 0, 1, 0;
     p.B s * x, 1, 0, p.C s * x ^ 2]

def k (s : K) : K := p.B s ^ 2 / p.A s ^ 2 - p.C s
def f (s : K) : K := p.B s / p.A s ^ 2

def d (s : K) : K := p.ξ s / p.ρ s
def D (s : K) : K := p.ρ s * difZ p.ξ s 1 - p.ξ s * difZ p.ρ s 1
def E (s : K) : K := (p.ρ s / p.A s) ^ 2

def ψ (s : K) : K := integralZ (boxZ 0 s) (fun x => 1 / p.ρ x ^ 2)
def W (s : K) : K := integralZ (boxZ 0 s) (fun x => 1 / p.A x ^ 2 - p.f x * p.ξ x)
def S (s : K) : K := integralZ (boxZ 0 s) (fun x => p.B x / p.A x)

def Φ : K := p.ψ (2 * K.pi) / (2 * K.pi)
def Ω : K := -(p.S (2 * K.pi) / (2 * K.pi))
def c : K := p.W (2 * K.pi) / (4 * K.pi)
def κ : K := -p.Ω + p.Φ / 2

/-- Floquet clock (has additive period 2π). -/
def θ (s : K) : K := p.ψ s / p.Φ

/-- Site translation, a plane isometry; pulling back by it
moves a hard wave of pitch `y` to pitch `y-h`. -/
def site (h : K) (u : X4) : X4 :=
  let s := u 3
  let x := u 2
  let v := difZ p.ξ s 1
  ![u 0 + h * p.W s,
    u 1 - h * (v * x + u 0) - h ^ 2 / 2 * (v * p.ξ s + p.W s),
    x + h * p.ξ s,
    s]

def retune (h : K) (l : Label) : Label :=
  ((l.b - h * l.q, l.q), l.ell + p.c * h * (2 * l.b - h * l.q))

def tune (l : Label) (σ : K) : K := l.ell + p.c * l.b ^ 2 / l.q + σ * p.Ω

/-- Phase in the common-clock convention (geon paper E2, "The periodic
oscillator", second diagonalization). Includes the toric character and
Fourier phase. Polarization `σ` is ±1, with circular tensor convention
`(dx + i σ A dY) ^ 2`. -/
def phase (l : Label) (σ : K) (u : X4) : K :=
  let s := u 3
  l.q * p.site (-l.pitch) u 1 + σ * p.S s +
    l.q * difZ p.ρ s 1 / (2 * p.ρ s) * (u 2 - l.pitch * p.ξ s) ^ 2 +
    p.tune l σ * p.θ s

end Plane

structure Drift where
  ct : K
  cz : K
  cu : K
  τ : K
  dz : K

structure Frame extends Plane, Drift where
  α : K

namespace Frame

variable (f : Frame)

def t (u : X4) : K := f.α * f.ct * u 0 + f.τ * u 3

def z (u : X4) : K := f.α * f.cz * u 0 + f.α ^ 2 * f.cu * u 1 + f.dz * u 3

def move (u : X4) : X4 := ![f.t u, f.z u, f.α * u 2, u 3]

def back (u : X4) : X4 :=
  let Y := (u 0 - f.τ * u 3) / (f.α * f.ct)
  ![Y, (u 1 - f.dz * u 3 - f.α * f.cz * Y) / (f.α ^ 2 * f.cu), u 2 / f.α, u 3]

/-- Convert physical frequencies to a Penrose label with the twist of
the return condition. -/
def lab (ν : Freq) : Label :=
  ((f.α * (f.ct * ν.1 + f.cz * ν.2), f.α ^ 2 * f.cu * ν.2),
    f.τ * ν.1 + f.dz * ν.2)

end Frame

/-! ## The standard part model -/

structure Model where
  A : ℝ → ℝ
  B : ℝ → ℝ
  C : ℝ → ℝ
  ρ : ℝ → ℝ
  ξ : ℝ → ℝ

namespace Model

variable (p : Model)

def k (s : ℝ) : ℝ := p.B s ^ 2 / p.A s ^ 2 - p.C s
def f (s : ℝ) : ℝ := p.B s / p.A s ^ 2

def d (s : ℝ) : ℝ := p.ξ s / p.ρ s
def D (s : ℝ) : ℝ := p.ρ s * deriv p.ξ s - p.ξ s * deriv p.ρ s
def E (s : ℝ) : ℝ := (p.ρ s / p.A s) ^ 2

def ψ (s : ℝ) : ℝ := ∫ x in 0..s, 1 / p.ρ x ^ 2
def W (s : ℝ) : ℝ := ∫ x in 0..s, 1 / p.A x ^ 2 - p.f x * p.ξ x
def S (s : ℝ) : ℝ := ∫ x in 0..s, p.B x / p.A x

def Φ : ℝ := p.ψ (2 * Real.pi) / (2 * Real.pi)
def Ω : ℝ := -(p.S (2 * Real.pi) / (2 * Real.pi))
def c : ℝ := p.W (2 * Real.pi) / (4 * Real.pi)
def κ : ℝ := -p.Ω + p.Φ / 2

/-- Floquet clock (has additive period 2π). -/
def θ (s : ℝ) : ℝ := p.ψ s / p.Φ

/-- Longitudinal component at zero transverse position in the
ground-state mean test. Here spin is −1 and charge scaled to 1.
To explain the formula:

* Suppress characters and use the real reversible normalization of
  `phase` above, times the positive Gaussian with prefactor
  `1 / √(Aρ)`, for the scalar screen coefficient. Its value at
  zero transverse position is `g` below.
* Put `D₀ = ∂x + (b−Bx)/A`. By light gauge and zero divergence
  the `ss` component is `(-D₀² + i A'/A)` applied to the screen
  coefficient. The connection contribution here comes from the
  symmetric part of the screen derivative of the null vector with
  s-component one.
* Applying `D₀` once at zero gives the multiplier
  `b (ξ/ρ² + 1/A + i(ξ' − ξ ρ'/ρ))`. A second application and
  substitution of the limiting on-shell `b² = κ / (-c)` give
  this definition. It is the same for either sign.
-/
def ground (s : ℝ) : ℂ :=
  let u : ℝ := p.κ / (-p.c)
  let L : ℝ := p.ξ s / p.ρ s ^ 2 + 1 / p.A s
  let N : ℝ := deriv p.ξ s - p.ξ s * (deriv p.ρ s / p.ρ s)
  let r : ℝ := -(u * p.d s ^ 2 / 2)
  let j : ℝ := -(u / 2 * (N * p.ξ s + p.W s)) - p.S s - p.ψ s / 2
  let g := ((Real.exp r / Real.sqrt (p.A s * p.ρ s) : ℝ) : ℂ) * Complex.exp (j * Complex.I)
  let real : ℝ := 1 / p.ρ s ^ 2 + p.B s / p.A s
  let imag : ℝ := deriv p.A s / p.A s - deriv p.ρ s / p.ρ s
  g * (real + imag * Complex.I - u * (L + N * Complex.I)^2)

def gMean : ℝ :=
  (∫ s in (0:ℝ)..(2 * Real.pi), (p.ground s).re) / (2 * Real.pi)

structure Reg (u : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 6 u
  even : Function.Even u
  periodic : Function.Periodic u (2 * Real.pi)

structure Valid : Prop where
  A_reg : Reg p.A
  B_reg : Reg p.B
  C_reg : Reg p.C
  ρ_reg : Reg p.ρ
  ξ_reg : Reg p.ξ
  A_pos (s : ℝ) : 0 < p.A s
  ρ_pos (s : ℝ) : 0 < p.ρ s
  ξ_pos (s : ℝ) : 0 < p.ξ s
  vacuum (s : ℝ) : p.C s = -(deriv (deriv p.A) s) / p.A s + p.B s ^ 2 / (2 * p.A s ^ 2)
  width (s : ℝ) : deriv (deriv p.ρ) s + p.k s * p.ρ s = 1 / p.ρ s ^ 3
  center (s : ℝ) : deriv (deriv p.ξ) s + p.k s * p.ξ s = p.f s

def SameAngle (s t : ℝ) : Prop := ∃ k : ℤ, s = t + k * (2 * Real.pi)

/-- The interaction conditions, on a finite-order model. It is not
necessary that the nonzero critical values be distinct (the
second-order check for resolving critical copies applies anyway). -/
structure JCond : Prop extends Valid p where
  c_neg : p.c < 0
  κ_pos : 0 < p.κ
  Φ_gt : 1.40 < p.Φ
  Φ_lt : p.Φ < 1.45
  A_var : ∃ s t, p.A s ≠ p.A t
  morse (s : ℝ) : deriv p.D s = 0 → deriv (deriv p.D) s ≠ 0
  crit_ne (s : ℝ) : deriv p.D s = 0 → p.D s ≠ 0
  triple (s t : ℝ) : ¬ SameAngle s t →
    p.d s = p.d t → p.D s = p.D t → p.E s = p.E t →
    SameAngle s (-t) ∧ p.D s = 0 ∧ deriv p.E s ≠ 0
  gMean_ne : p.gMean ≠ 0

end Model

/-! ## Validity conditions -/

namespace Plane

structure Reg (u : K → K) (w : ℝ) : Prop where
  lifts : Lifts u
  hol (s : K) : Hol u (disc w s)
  even : Function.Even u
  periodic (s i : K) : IntK i → u (s + i * (2 * K.pi)) = u s

/-- Agreement with a real profile through order six. -/
def ModelsSix (u : K → K) (v : ℝ → ℝ) : Prop :=
  ∀ j : ℕ, j ≤ 6 → ∀ s t, Shadows s t →
    Shadows (iterZ j u s (fun _ => 1)) (iteratedDeriv j v t)

structure Models (p : Plane) (q : Model) : Prop where
  A : ModelsSix p.A q.A
  B : ModelsSix p.B q.B
  C : ModelsSix p.C q.C
  ρ : ModelsSix p.ρ q.ρ
  ξ : ModelsSix p.ξ q.ξ

structure Valid (p : Plane) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  A_reg : Reg p.A w
  B_reg : Reg p.B w
  C_reg : Reg p.C w
  ρ_reg : Reg p.ρ w
  ξ_reg : Reg p.ξ w
  A_pos (s : K) : 0 < p.A s
  ρ_pos (s : K) : 0 < p.ρ s
  ξ_pos (s : K) : 0 < p.ξ s
  vacuum (s : K) : p.C s = -(difZ (fun t => difZ p.A t 1) s 1) / p.A s +
                            p.B s ^ 2 / (2 * p.A s ^ 2)
  width (s : K) : difZ (fun t => difZ p.ρ t 1) s 1 + p.k s * p.ρ s = 1 / p.ρ s ^ 3
  center (s : K) : difZ (fun t => difZ p.ξ t 1) s 1 + p.k s * p.ξ s = p.f s
  has_model : ∃ q : Model, q.JCond ∧ p.Models q

end Plane

structure Drift.Valid (d : Drift) (w : ℝ) : Prop where
  τ_pos : 0 < d.τ
  ct_ne : d.ct ≠ 0
  cu_ne : d.cu ≠ 0
  ct_price : Price (-w) d.ct
  cz_price : Price (-w) d.cz
  cu_price : Price (-w) d.cu
  τ_price : Price (-w) d.τ
  dz_price : Price (-w) d.dz
  ct_inv_price : Price (-w) d.ct⁻¹
  cu_inv_price : Price (-w) d.cu⁻¹
  τ_inv_price : Price (-w) d.τ⁻¹

structure Frame.Valid (f : Frame) (w : ℝ) : Prop where
  plane : f.toPlane.Valid w
  drift : f.toDrift.Valid w
  α_pos : 0 < f.α

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
