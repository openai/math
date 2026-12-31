module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Basics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.Euclidean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyFields
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Detection test

Certificate needed from ADS, formulated entirely
for ordinary reals. The functional tested is the discounted observation on
the radial radiation, stopped at any sufficiently late window. The
condition is robust both to per-step errors in the radial dynamics
and to instantaneous reading errors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false

@[expose] public section

noncomputable section

open Years Ultra
open scoped Real
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean

namespace Detect

def knobMatrix [Dial] (A : Dial.V →L[ℝ] Dial.V) :
    Matrix (Fin Dial.size) (Fin Dial.size) ℝ :=
  Matrix.of fun i j => A (EuclideanSpace.single j 1) i

variable [Request] [Design] [Moment]

-- Also `startListening`, `endListening` in the readout module.

abbrev listenLo [Tempo] : ℝ := c 196 * Real.log d⁻¹ / sigma
abbrev listenHi : ℝ := m ^ (-0.9 : ℝ)

variable [Dial]

/-- `h j ω` is the observation in window j on the ray initially
in direction ω. The history hypothesis is pointwise in ω. -/
def Admits (step : S2 → ℝ → S2 → ℝ → Prop)
    (T : ℝ → S2 → Dial.V) (h : ℕ → S2 → Dial.V) : Prop :=
  ∀ ω, ∃ (n : ℕ → S2) (e : ℕ → ℝ),
    n 0 = ω ∧ e 0 = 1 ∧
    (∀ j : ℕ, (j : ℝ) + 1 ≤ listenHi → step (n j) (e j) (n (j+1)) (e (j+1))) ∧
    ∀ j : ℕ, (j : ℝ) ≤ listenHi →
      0 < e j ∧ e j ≤ 2 ∧
      ‖h j ω - e j • T (2*π*j) (n j)‖ ≤ M ^ (0.1 : ℝ)

variable [Tempo]

def reading (A : Dial.V →L[ℝ] Dial.V) (h : ℕ → S2 → Dial.V) (n : ℕ)
    (probe : ℝ → ℝ) : Dial.V :=
  sigma • ∑ j ∈ Finset.Ico 10 n,
    (NormedSpace.exp ((-sigma * (2*π*j)) • A))
      (∫ ω : S2, probe (ω.val 2 / belt) • h j ω ∂area2)

end Detect

open Detect

variable [Request] [Design] [Dial]

def Detects [Moment] [Tempo] (step : S2 → ℝ → S2 → ℝ → Prop)
    (A : Dial.V →L[ℝ] Dial.V) (T : ℝ → S2 → Dial.V) (p : Palette) : Prop :=
  ∀ h : ℕ → S2 → Dial.V, (∀ j : ℕ, (j : ℝ) ≤ listenHi → Continuous (h j)) →
    Admits step T h →
    ∀ n : ℕ, listenLo ≤ n → (n : ℝ) ≤ listenHi → ∀ u : Dial.V,
      ‖u‖ ≤ cost * ‖reading A h n (p.mix u)‖

abbrev WellPainted [Scene] (p : Hy Palette) : Prop :=
  @PaintOK _ _ _ _ ⟨@p⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
