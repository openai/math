module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Atlas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierDefs

/-!
# Ring classes

The two-phase class ℛ on a private disk (ADS). This
package is for the *sharp* information; the background width, size,
liftability etc. can be tracked separately.

Our variant:

* Use ring units (ring at Euclidean radius 1). Thus the charged
  localization width is τ².
* Add a spectator pair φ of offsets of the fiber phases. We always
  measure phases in cycles.
* Instead of charges up to a fixed truncation, ask for approximation,
  to any price, by trigonometric polynomials (ordinary finite degree).
* Arcs test conormal regularity through the core, on the `τ² + |gap|`
  radial scale, with ordinary angular scale. These tests only go out to
  a fixed radius 7/5, leaving the outer region to the background width.
* Extrinsic (Cartesian-component) version: also permit slow dependence
  on the axial angle. This lets us work with the same class for scalars,
  components of derivatives in a Cartesian frame, etc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

namespace Luma

variable [Request] [Design] [Block]

/-! ### Meridian and ring geometry -/

def gap (Z : KV 2) := Z ⬝ᵥ Z - 1

/-- Signed radial gap measure is O(τ²), up to arbitrary small powers. -/
def Ring (Z : KV 2) : Prop := Price 0 (gap Z / τZ ^ 2)

/-- Strictly inside the core at shadow level. -/
def Core (Z : KV 2) : Prop := ∃ r : ℝ, Shadows (Z ⬝ᵥ Z) r ∧ r < (7 / 5) ^ 2

def depth (Z : KV 2) := τZ ^ 2 + |gap Z|

/-- Sharp arcs, testing slow angular derivatives as well as radial
derivatives even through the ring; smaller radial width closer in. -/
structure Curve (z : K → KV 2) : Prop where
  arc : Arc z
  core : Core (z 0)
  close : ∀ t ∈ delta, High 0 (z t - z 0)
  radial : ∀ t ∈ delta, High 0 ((gap (z t) - gap (z 0)) / depth (z 0))

/-- Sharp regularity test for unmodulated coefficients. -/
def SmoothCore {A : Type} [Arcs A] (f : KV 2 → A) : Prop :=
  ∀ ⦃z⦄, Curve z → Arc (fun t => f (z t))

/-! ### Polar coordinates -/

def polar (ρ θ : K) := vec2 (ρ * θ.cos) (ρ * θ.sin)

def polarLog (x θ : K) := polar (τZ ^ 2 * x).exp θ

def radius (Z : KV 2) := K.sqrt (Z ⬝ᵥ Z)

def height (Z : KV 2) := (radius Z).log / τZ ^ 2

/-- Arbitrary branch, measured in radians. -/
def angle (Z : KV 2) : K := Classical.epsilon fun θ => polar (radius Z) θ = Z

/-- Contribution (cycles) of angular winding to the phases. -/
def turn (wind Z : KV 2) := (angle Z / (2 * K.pi)) • wind

/-! ### Intrinsic class -/

variable {A : Type} [AddCommGroup A] [Module K A]

/-- Trigonometric condition: only ordinary lattice frequencies.
At a lattice point, `Limited` (finite bound, not `Price 0`) means a
standard integer vector. For general outputs we test by linear forms. -/
structure Trig (f : KV 2 → A) : Prop where
  periodic : PeriodicZ f
  scalar (L : A →ₗ[K] KC) : Lifts (fun ψ => L (f ψ))
  finite (L : A →ₗ[K] KC) {k : KV 2} : CartInt k →
    fourierCoeffZ (fun ψ => L (f ψ)) k ≠ 0 → Limited k

/-- `f Z ψ` uses phases `ψ` in cycles after the fiber translation but
before adding in `turn`. Thus e.g.
`f Z ψ := a Z * waveZ k (ψ + turn wind Z)`. The last test uses frozen
*total* phases. No assumption of joint liftability. -/
structure Reg [Arcs A] (wind : KV 2) (D : Set (KV 2)) (f : KV 2 → KV 2 → A) : Prop where
  trig {Z} : Z ∈ D → Trig (f Z)
  soft {Z} : Z ∈ D → ¬ Ring Z → ∀ ψ, f Z ψ = f Z 0
  arc {z} : Curve z → Set.MapsTo z delta D → ∀ ψ,
    Arc (fun t => f (z t) (ψ - turn wind (z t)))

/-- Demodulated coefficient in the case of complex output. -/
def coeff [Prices A] [Arcs A] [Cart A] [Module KC A]
    (wind : KV 2) (f : KV 2 → KV 2 → A) (k Z : KV 2) : A :=
  waveZ (-k) (turn wind Z) • fourierCoeffZ (f Z) k

end Luma

/-! ### Extrinsic class -/

variable [Request] [Design] [Block]

/-- Ring data: location in compact meridian coordinates, winding
numbers and fiber frequencies in computational coordinates. -/
structure Lamp where
  wind : KV 2
  center : KV 2
  size : K
  freq : KV 2
  num : KV 2

namespace Lamp

variable (l : Lamp)

def mer (Z : KV 2) := l.center + l.size • Z

/-- Cartesian coordinates, `u` azimuth in radians. -/
def X (Z : KV 2) (t u : K) := AxK.polar (stack2 (vec2 t u) (Atlas.mer (l.mer Z)))

/-- Fiber translation of the phases, in cycles. -/
def phase (t u : K) := t • l.freq + u • l.num

/-- State with `ψ` the phases after fiber translation. -/
def state (Z : KV 2) (t u : K) (ψ : KV 2) := (ψ - l.phase t u, l.X Z t u)

variable {A : Type}

def profile (g : KV 2 × KV 4 → A) (Z : KV 2) (t u : K) (ψ : KV 2) :=
  g (l.state Z t u ψ)

/-- Cartesian field with extra arguments φ (spectator offsets of the
phases). After the fiber translation, require independence of time,
slow variation around azimuth, and the intrinsic class at each azimuth. -/
structure Shines [AddCommGroup A] [Module K A] [Arcs A]
    (D : Set (KV 2)) (g : KV 2 × KV 4 → A) : Prop where
  still {Z} : Z ∈ D → ∀ t u ψ, l.profile g Z t u ψ = l.profile g Z 0 u ψ
  slow {Z} : Z ∈ D → ∀ u ψ, Hol (fun v => l.profile g Z 0 v ψ) (disc 0 u)
  reg (u : K) : Luma.Reg l.wind D (fun Z => l.profile g Z 0 u)

end Lamp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T
