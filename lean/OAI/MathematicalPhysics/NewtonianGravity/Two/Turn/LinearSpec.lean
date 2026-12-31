module

public import OAI.MathematicalPhysics.NewtonianGravity.FlowDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Pair.Plane

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Turn

open Real Filter
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.Pair

/-- Preferred rotation angles as functions of a multiplier near 1. We only need
existence of a good phase: in particular don't aim for measure statements. -/
structure Phases (θ : ℝ → Pair) : Prop where
  smooth : ∀ᶠ u in 𝓝 1, ContDiffAt ℝ ∞ θ u
  east : deriv (fun u => (θ u).1) 1 ≠ 0
  north : deriv (fun u => (θ u).2) 1 ≠ 0
  dense (a b : ℝ) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Tendsto (fun n => Pair.rot (φ n * (θ 1).1)) atTop (𝓝 (Pair.rot a)) ∧
      Tendsto (fun n => Pair.rot (φ n * (θ 1).2)) atTop (𝓝 (Pair.rot b))

/-- Rotate the two pairs. -/
def rotate (p : Pair) (x : Pair × Pair) : Pair × Pair :=
  (Pair.rot p.1 x.1, Pair.rot p.2 x.2)

namespace Transmission

/-- The linear ODE evolves three pairs (Y,K) where Y is shape variation multiplied
by √ρ, K the corresponding normalized velocity. Cut size is ρ².
Order: east and north bend pairs, then the longitudinal pair. -/
abbrev State := (Pair × Pair) × Pair

/-- Natural oscillation frequency. -/
def freq (ν : ℝ) : ℝ := √(2*ν - 9/4)

def gen (k v : ℝ) (z : Pair) : Pair :=
  (-(3/2 * v) * z.1 + 2 * z.2, k * z.1 + 3/2 * v * z.2)

/-- Linearized dynamics about a homographic motion. Clock t is such that
the rate of physical time is 2ρ³/b for central speed b. Here v = ρ'/ρ,
and 2r is the rate of rotation. -/
def rhs (ν v r : ℝ) (z : State) : State :=
  ((gen (-ν) v z.1.1 - (2*r) • z.2, gen (-ν) v z.1.2),
   gen (2*ν) v z.2 + (2*r) • z.1.1)

def OnTurn (ν : ℝ) (z : ℝ → State) : Prop :=
  ∀ t, HasDerivAt z (rhs ν (tanh t) (cosh t)⁻¹ (z t)) t

def OnRecollapse (ν : ℝ) (z : ℝ → State) : Prop :=
  ∀ t, HasDerivAt z (rhs ν (-(tanh t)) 0 (z t)) t

/-- Oscillator encoding at limiting sign s of radial velocity. The real part
reads Y; positive frequency for log ρ. -/
def encode (ν : ℝ) (s : Side) (x : Pair) : ℂ :=
  ⟨x.1, (3/2 * x.1 - s.time (2 * x.2)) / freq ν⟩

def wave (ν t : ℝ) : ℂ :=
  Complex.exp (↑(freq ν * t) * Complex.I)

/-- An asymptotic datum realized along a sequence going to one end. Here `s` is
limiting radial sign, `dir` direction of clock. Sample phase Ψ; L gauges amplitudes ξ. -/
def Sample (ν : ℝ) (z : ℝ → State) (s dir : Side) (Ψ L : ℝ) (ξ : ℂ × ℂ) : Prop :=
  ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
    Tendsto (fun n => wave ν (t n)) atTop (𝓝 (wave ν Ψ)) ∧
    ∃ w : Pair × Pair, Tendsto (fun n => z (dir.time (t n))) atTop (𝓝 (w, 0)) ∧
      encode ν s w.1 = wave ν (-L) * ξ.1 ∧
      encode ν s w.2 = wave ν (-L) * ξ.2

/-- Frames in which oscillator transmission will be standardized. -/
abbrev Frames := (Pair →L[ℝ] ℂ) × (Pair →L[ℝ] ℂ)

def read (A : Frames) (x : Pair × Pair) : ℂ × ℂ :=
  (A.1 x.1, A.2 x.2)

/--
Oscillator transmission.

* On a turn, the frame coordinates x are preserved. On recollapse (from `s`=future
  to `s`=past), they rotate. Hence turn, recollapse, turn, ... , turn just applies an
  iterate of the rotation. By varying the spin multiplier u we control both angles.
* Phase conventions: for recollapse sample shrinking radii
  ρₙ = R exp(-2πn/ω); as ρ = b / cosh t this gives Ψ = L = log(2b/R). For the turn
  sample in the opposite direction at ρ = R exp(2πn/ω)/σ₀ in inner units where
  spin = u. As ρ = (u/b) cosh t this gives Ψ = log(2bR/(σ₀u)) = d-log u-L,
  where σ₀ = 4b² exp(-d). The same gauge L thus reads both sets of samples.
-/
structure GoodAt (ν d u : ℝ) (p : Pair) (A : Side → Frames) : Prop where
  east (s) : Function.Bijective (A s).1
  north (s) : Function.Bijective (A s).2
  turn (L : ℝ) {z} (hz : OnTurn ν z) (x : Side → Pair × Pair)
      (hs : ∀ s, Sample ν z s s (d - log u - L) L (read (A s) (x s))) :
    x .future = x .past ∧ (x .past = 0 → z = 0)
  recollapse (L : ℝ) {z} (hz : OnRecollapse ν z) (x : Side → Pair × Pair)
      (hs : ∀ s, Sample ν z s s.flip L L (read (A s) (x s))) :
    x .past = rotate p (x .future) ∧ (x .future = 0 → z = 0)

end Transmission

open Transmission

/-- Linear Euler transmission theorem. -/
def LinearSpec : Prop :=
  ∀ ν : ℝ, 11/8 ≤ ν →
    ∃ (d : ℝ) (θ : ℝ → Pair) (A : Side → ℝ → Frames), Phases θ ∧
      ∀ᶠ u in 𝓝 1, (∀ s, ContDiffAt ℝ ∞ (A s) u) ∧
        GoodAt ν d u (θ u) (fun s => A s u)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Turn
