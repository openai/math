module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Config
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Collar.CommonEmptyGeoCollar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseNormal

/-!
# A two-term model in a lab time window

Disk compact metrics, future convention. We want to compare

1. actual finite-time optical observations on a slowly varying background;
2. finite-time observations on a truly periodic metric;
3. first variations on the empty disk;
4. second variations (the term we keep in time-delay and lens calculations).

A `Prism` captures the intermediate data needed in both the metric and the
optical comparisons. We can differ from the direct oscillator vacuum
expansion by

* a **tilted** background (order-2 change of lapse and angular velocity),
* gauge *supported away from the wall*.

`image` is the periodic metric approximation. `shine` models a variation
with the tilt and gauge held fixed. The socket between oscillator solutions
(`med1`, `med2`) and optical expansions is particularly simple because
one can literally use the same fields to approximate the pump and the
Jacobi columns in a window.

See also: ADS construction of the passive readout (windowed delay).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Real ContDiff Matrix Matrix.Norms.Elementwise

def glow [OptNorm] [Request] [Design] [Moment] : ℝ := √(M / (2 * qOpt))

/-- Real wave datum. -/
def both (v : GravOsc) : GravPair := (v, star v)

section
variable [SecMetric]

def line1 (v : GravOsc) : Rep :=
  fun x => (med1 (both v) x).map Complex.re

def line12 (v w : GravOsc) : Rep :=
  fun x => (med2 (both v) (both w) x).map Complex.re

def line2 (v : GravOsc) : Rep := (1/2 : ℝ) • line12 v v
end

structure Prism where
  a : ℝ
  d0 : ℝ
  «ω» : V 3
  wave : GravOsc
  lens : V 4 → V 4
  gain : V 4 → ℝ

namespace Prism

def kick [OptNorm] (p : Prism) : ℝ := p.a ^ 2 * (2 * qOpt) / π

def base [OptNorm] (p : Prism) : Rep :=
  Collar.shift (p.kick * p.d0) (p.kick • p.ω)

def act (p : Prism) (g : Rep) : Rep :=
  fun x => (p.gain x ^ 2)⁻¹ • pull (g (p.lens x)) (jacmat p.lens x)

variable [SecMetric]

def k1 (p : Prism) : Rep := line1 p.wave
def k2 (p : Prism) : Rep := line2 p.wave
def cross (p : Prism) (v : GravOsc) : Rep := line12 p.wave v

def shine (p : Prism) (v : GravOsc) : Rep :=
  p.act (line1 v + p.a • p.cross v)

/-- A regular lens: periodic, inversion-symmetric, supported away from
the wall. And regularity bounds for the screw parameters and the first
two terms of the metric expansion. -/
structure Clear (p : Prism) (R : ℝ) : Prop where
  pos : 0 < p.a
  d0 : |p.d0| ≤ R
  omega : ‖p.ω‖ ≤ R
  smoothLens : ContDiff ℝ ∞ p.lens
  smoothGain : ContDiff ℝ ∞ p.gain
  stepLens (x) : p.lens (x + tx (2 * π) 0) = p.lens x + tx (2 * π) 0
  stepGain (x) : p.gain (x + tx (2 * π) 0) = p.gain x
  invLens (x) : p.lens (-eta 4 *ᵥ x) = -eta 4 *ᵥ p.lens x
  invGain (x) : p.gain (-eta 4 *ᵥ x) = p.gain x
  posGain (x) : 0 < p.gain x
  ratio (x) : defZ (p.lens x) = p.gain x * defZ x
  smallLens (x) : jnorm 21 (p.lens - id) x ≤ p.a * R
  smallGain (x) : jnorm 21 (p.gain - 1) x ≤ p.a * R
  collar (x) : defZ x ≤ R⁻¹ → p.lens x = x ∧ p.gain x = 1
  state : Grav.State p.wave
  bound1 (x) (hx : 0 ≤ defZ x) : jnorm 20 p.k1 x ≤ R
  bound2 (x) (hx : 0 ≤ defZ x) : jnorm 20 p.k2 x ≤ R
  inv1 (x) (hx : 0 ≤ defZ x) : pull (p.k1 (-eta 4 *ᵥ x)) (-eta 4) = p.k1 x
  inv2 (x) (hx : 0 ≤ defZ x) : pull (p.k2 (-eta 4 *ᵥ x)) (-eta 4) = p.k2 x

variable [OptNorm]

def dress (p : Prism) : Rep := p.base + p.a • p.k1 + p.a ^ 2 • p.k2

def image (p : Prism) : Rep := p.act p.dress

variable [Request] [Design] [Moment]

def Open (s : ℝ) (x : V 4) : Prop :=
  |x 0 - s| ≤ d ^ (-3 : ℝ) ∧ 0 ≤ defZ x

structure Ready (p : Prism) : Prop extends p.Clear (M ^ (-0.001 : ℝ)) where
  a : p.a = glow

/-- Metric comparison, to be used with `Puffer`. -/
structure Fits (p : Prism) (g : Rep) (s : ℝ) : Prop extends p.Ready where
  approx (x) (hx : Open s x) : jnorm 20 (g - p.image) x ≤ M ^ (1.4 : ℝ)

/-- Column comparison, to be used after reversal and taking real
part with suitable phase. -/
structure Caught (p : Prism) (v : GravOsc) (col : Rep) (s : ℝ) : Prop where
  state : Grav.State v
  bound1 (x) (hx : 0 ≤ defZ x) : jnorm 20 (line1 v) x ≤ M ^ (-0.001 : ℝ)
  bound2 (x) (hx : 0 ≤ defZ x) : jnorm 20 (line2 v) x ≤ M ^ (-0.001 : ℝ)
  cross (x) (hx : 0 ≤ defZ x) : jnorm 20 (p.cross v) x ≤ M ^ (-0.001 : ℝ)
  smooth (x) (hx : Open s x) : ContDiffAt ℝ ∞ col x
  symm (x) (hx : Open s x) : (col x).IsSymm
  wall (x) (hx : Open s x) : defZ x = 0 → col x = 0
  approx (x) (hx : Open s x) : ‖col x - p.shine v x‖ ≤ M ^ (0.85 : ℝ)

end Prism

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
