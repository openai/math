module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian driving noise: definitions
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat

set_option autoImplicit false

open ProbabilityTheory MeasureTheory Filter

/-- Independent standard Gaussian coordinates. -/
def gauss (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

instance (ι : Type) [Fintype ι] : IsProbabilityMeasure (gauss ι) := by
  unfold gauss; infer_instance

/-- Events of overwhelming probability. -/
def safe (N : Scale) (ι : ℋ Type) [∀ [Cur], Fintype ι] : Filter (ℋ (ι → ℝ)) :=
  ⨅ s : ℋ (Set (ι → ℝ)), ⨅ (_ : N.Negl ((gauss ι).real sᶜ)),
    principal {x | Ev (x ∈ s)}

/-- Scalar-output estimate under a WW budget: applying the noise
tensor to the input safely respects the budget across the whole
parameter space. For White prices, use `WickOK.simultaneous`. -/
structure WickOK (N : Scale) {ι A : ℋ Type} [∀ [Cur], Fintype ι] [∀ [Cur], Fintype A]
    (w : ℋ ((ι → ℝ) → A → ℝ)) : Prop where
  ww {P : ℋ Type} {d : ℝ} {m : ℋ (P → A → Unit → ℂ)} (h : Ev (WW (N.val ^ d) m)) :
    ∀ᶠ (x : ℋ (ι → ℝ)) in safe N ι, ∀ p : ℋ P, N.Bd d (∑ a, w x a * m p a ())

/-! Wick monomials up to order four, via single-index recursion -/

variable {ι : Type}

def wick1 (x : ι → ℝ) (a : ι) : ℝ := x a

variable [DecidableEq ι]

def wick2 (x : ι → ℝ) : ι × ι → ℝ
  | (a, b) => x a * x b - if a = b then 1 else 0

def wick3 (x : ι → ℝ) : ι × ι × ι → ℝ
  | (a, b, c) => x a * wick2 x (b, c) -
      (if a = b then x c else 0) - (if a = c then x b else 0)

def wick4 (x : ι → ℝ) : ι × ι × ι × ι → ℝ
  | (a, b, c, d) => x a * wick3 x (b, c, d) -
      (if a = b then wick2 x (c, d) else 0) -
      (if a = c then wick2 x (b, d) else 0) -
      (if a = d then wick2 x (b, c) else 0)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat
