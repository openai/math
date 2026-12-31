module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Weighted Sobolev convention on Cauchy data

These are the relative norms of §Launch. Use squared norms (possibly infinite)
to simplify the statement of finiteness, with order through `j` inclusive.
Applied to differences of data in fixed Cartesian components.

No weak derivatives needed: use on fields differentiable through the order
indicated. As usual we take classical Sobolev norms using the full derivative
of each order (operator norm; same topology as summing over components and
multi-indices by finite-dimensional norm equivalence).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace WideNorm

/-- Index zero is the compact core; index n+1 is the dyadic annulus n. -/
def zone : ℕ → Set (V 3)
  | 0 => {x | rad x < 2}
  | _ + 1 => {x | 1/2 < rad x ∧ rad x < 2}

def scale : ℕ → ℝ
  | 0 => 1
  | n + 1 => 2^n

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def energy (j : ℕ) (f : V 3 → F) (x : V 3) : ENNReal :=
  ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i f x‖ₑ ^ 2

/-- Squared norm at weight w/2. -/
def wtSq (j w : ℕ) (f : V 3 → F) : ENNReal :=
  ∑' n, ENNReal.ofReal (scale n) ^ w *
    ∫⁻ x in zone n, energy j (fun y => f (scale n • y)) x

end WideNorm

/-- Squared norm on pairs, with weights 1/2 and 3/2, for the Wide topology. -/
def wideSq (j : ℕ) (d : Data) : ENNReal :=
  WideNorm.wtSq j 1 d.h + WideNorm.wtSq (j - 1) 3 d.k

namespace Data

/-- Exact positive-mass Schwarzschild horizontal data on the spatial end,
in isotropic coordinates. Used at radii above m/2. -/
def schwarzschild (m : ℝ) : Data :=
  fun x => ((1 + m / (2 * rad x)) ^ 4 • 1, 0)

def StaticEnd (d : Data) (m R : ℝ) : Prop :=
  ∀ x, R ≤ rad x → d x = schwarzschild m x

/-- Convenient decay condition on a data difference, implying Wide control. -/
structure Decays (j : ℕ) (d : Data) (ε : ℝ) : Prop where
  h : ∀ i ≤ j, ∀ x, (1 + rad x) ^ (i+1) * ‖iteratedFDeriv ℝ i d.h x‖ ≤ ε
  k : ∀ i ≤ j, ∀ x, (1 + rad x) ^ (i+2) * ‖iteratedFDeriv ℝ i d.k x‖ ≤ ε

end Data

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
