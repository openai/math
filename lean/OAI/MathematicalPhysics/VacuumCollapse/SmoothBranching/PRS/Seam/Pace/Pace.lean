module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# Abstract pacing lemma: interface

Model for the adiabatic correction argument of PRS I.D.6–7.
We solve an equation on paths, with controls. We say `u : ℝ → Point X Y`
solves if the residual path vanishes. Point components:

* a real slow station parameter (selector);
* a control variable in X;
* an unknown in Y. Residual is unknown minus update.

We ask for:

* an arc of stationary solutions, over [−1,1];
* Lipschitz control of update near slow paths, with exponential
  locality and causality (depends only on *future*);
* smoothing effect of update, as a compactness test for secants;
* mode test on secants at any station, giving surjectivity for each
  frequency, and allowing any exponential tilt at the last station.

The result is `Pace.Solver`. With selector progressing slowly along
the arc, it gives an exact solution, even exponentially asymptotic
in the past and exactly stationary from some point on.

All secant tests and slowness of paths use the level-0 ultrapower.
No uniformity across different models is needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Pace

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped FastInstances

open Ultra

/-- State including controls. -/
abbrev Point (X Y : Type) := ℝ × X × Y

/-- Pace progression, clamped; s is pace times physical time. -/
def clip (s : ℝ) : ℝ := max (-1) (min s 1)

structure Model (X Y : Type) where
  arc : ℝ → X × Y
  update : (ℝ → Point X Y) → ℝ → Y

variable {E : Type} [NormedAddCommGroup E]

/-- Localizing about an observation s, with profile f. -/
def Window (u : Hy (ℝ → E)) (s : Hy ℝ) (f : ℝ → E) : Prop :=
  ∀ (t : ℝ) (r : Hy ℝ), Near (𝓝 t) r → Near (𝓝 (f t)) (u (s+r))

/-- Future estimate hypothesis. -/
def Cost (c : ℝ) (u v : Hy (ℝ → E)) (s d : Hy ℝ) : Prop :=
  ∀ t : Hy ℝ, Ev (s ≤ t) → ‖u t - v t‖ ≲ d * Real.exp (c * (t-s))

variable [NormedSpace ℝ E]

def sec (d : ℝ) (x y : E) : E := d⁻¹ • (x - y)

/-- Real projection of multiplier z times mode exp(−λ t) with
complex amplitude x. -/
def wave (lam : ℂ) (x : E × E) (z : ℂ) (t : ℝ) : E :=
  let w := z * Complex.exp (-lam * t)
  w.re • x.1 - w.im • x.2

variable {X Y : Type}

namespace Model

variable (M : Model X Y)

def point (a : ℝ) : Point X Y := (a, M.arc a)

variable [NormedAddCommGroup X] [NormedAddCommGroup Y]

def residual (u : ℝ → Point X Y) (s : ℝ) : Y :=
  (u s).2.2 - M.update u s

/-- Every window freezes at some station. -/
structure Slow (u : Hy (ℝ → Point X Y)) : Prop where
  cont : Ev (Continuous u)
  frozen : ∀ s : Hy ℝ, ∃ a ∈ Icc (-1) 1, Window u s (fun _ => M.point a)

variable [NormedSpace ℝ X] [NormedSpace ℝ Y]

/-- Mode secant test. Only one mode is tested at a time.
Composition with any scalar complex multiplier z is tested so the
map gives both real and imaginary amplitudes (even at frequency 0). -/
def Symbol (c a : ℝ) (lam : ℂ)
    (L : ((X × Y) × (X × Y)) →ₗ[ℝ] (Y × Y)) : Prop :=
  ∀ (u v : Hy (ℝ → Point X Y)), M.Slow u → M.Slow v →
    Ev (∀ t, (u t).1 = (v t).1) →
    ∀ s d : Hy ℝ, Ev (0 < d) → d ≺ 1 →
      Window v s (fun _ => M.point a) →
      Cost c u v s d →
      ∀ x z, Window (fun t => sec d (u t).2 (v t).2) s (wave lam x z) →
        Near (𝓝 (wave lam (L x) z 0)) (sec d (M.residual u s) (M.residual v s))

structure Works (c : ℝ) : Prop where
  pos : 0 < c
  arc : ContinuousOn M.arc (Icc (-1) 1)
  stationary : ∀ a ∈ Icc (-1) 1, M.residual (fun _ => M.point a) = 0
  cont : ∀ u : Hy (ℝ → Point X Y), M.Slow u → Ev (Continuous (M.update u))
  lip : ∀ u v : Hy (ℝ → Point X Y), M.Slow u → M.Slow v →
    ∀ s d : Hy ℝ, Cost c u v s d →
      ‖M.update u s - M.update v s‖ ≲ d
  smooth : ∀ u v : Hy (ℝ → Point X Y), M.Slow u → M.Slow v →
    Ev (∀ t, (u t).1 = (v t).1 ∧ (u t).2.1 = (v t).2.1) →
    ∀ s d : Hy ℝ, Ev (0 < d) → d ≺ 1 → Cost c u v s d →
    ∃ y, ∀ t : Hy ℝ, Ev (s ≤ t) → t-s ≺ 1 →
      Near (𝓝 y) (sec d (M.update u t) (M.update v t))
  modes : ∀ a ∈ Icc (-1) 1, ∀ lam : ℂ, 0 ≤ lam.re → (lam.re = 0 ∨ a = 1) →
    ∃ L, M.Symbol c a lam L ∧ Function.Surjective L

/-- Exact solution with ends. -/
structure Runs (pace : ℝ) (u : ℝ → Point X Y) : Prop where
  selector : ∀ s, (u s).1 = clip (pace*s)
  zero : M.residual u = 0
  early : ∃ b, 0 < b ∧ ∀ᶠ s in atBot, ‖u s - M.point (-1)‖ ≤ Real.exp (b*s)
  late : ∀ᶠ s in atTop, u s = M.point 1

end Model

class Solver : Prop where
  solve {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (M : Model X Y) (c : ℝ) (pace : Hy ℝ) :
    M.Works c → Ev (0 < pace) → pace ≺ 1 →
    ∃ u : Hy (ℝ → Point X Y), M.Slow u ∧ Ev (M.Runs pace u)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Pace
