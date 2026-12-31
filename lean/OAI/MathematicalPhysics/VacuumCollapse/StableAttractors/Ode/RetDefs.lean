module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Retarded linear equations

Retarded (past integral) solution with exponentially stable linear
coefficient. Predicates for parameter dependence and differing flavors
of uniformity. See `Ret` for results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode

open scoped Accelerate FastAdditive

@[expose] public noncomputable section

set_option autoImplicit false

open Set Function Filter
open scoped Topology

variable {P E ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]

/-- Retarded solution of y' = A y + g. -/
def ret (A : ℝ → E →L[ℝ] E) (g : ℝ → E) (t : ℝ) : E :=
  ∫ r in Iic t, prop A r t (g r)

/-- Exponential stability on the past. -/
def Stable (A : ℝ → E →L[ℝ] E) (t : ℝ) : Prop :=
  COn 0 A (Iic t) ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ,
    ∀ r ≤ t, ∀ s ≤ r, ‖prop A s r‖ ≤ C * Real.exp (-δ * (r - s))

/-- Continuous near and bounded on the past. -/
def Past (g : ℝ → E) (t : ℝ) : Prop :=
  COn 0 g (Iic t) ∧ ∃ C, ∀ r ≤ t, ‖g r‖ ≤ C

/-- Ambient smoothness with bounded derivatives on the past,
locally uniformly in parameters. -/
def PastReg (k : ℕ∞) (f : P → ℝ → E) (p : P) (t : ℝ) : Prop :=
  ∀ n : ℕ, n ≤ k → ∃ C, ∀ᶠ q in 𝓝 p, ∀ r ≤ t, CAt n (uncurry f) (q, r) ∧
    ∀ w : List (ι ⊕ Unit), w.length ≤ n → ‖pds w (uncurry f) (q, r)‖ ≤ C

/-- Qualitative past regularity in ultrapower (no common bounds
or common parameter neighborhood required as we vary index). -/
def UPastReg (k : ℕ∞) (f : ℋ (P → ℝ → E)) (p : ℋ P) (t : ℋ ℝ) : Prop :=
  ∀ n : ℕ, n ≤ k → Ev (PastReg n f p t)

/-- Exponential stability with a fixed exponent and implied constants
from the gauge. In particular each representative can be taken stable
(see `UStable.stable` for the precise eventually-stability). -/
def UStable (G : Gauge) (A : ℋ (ℝ → E →L[ℝ] E)) (t : ℋ ℝ) : Prop :=
  Ev (COn 0 A (Iic t)) ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ r : ℋ ℝ, Ev (r ≤ t) → ∀ s : ℋ ℝ, Ev (s ≤ r) →
      G.Dom (prop A s r) (Real.exp (-δ * (r - s)))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode
