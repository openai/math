module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic


set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Blur

/-- Convolution with the uniform probability on `[-a,a]` (`a > 0`). -/
def mean (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ t in -a..a, f (x+t)) / (2*a)

/-- Convolution with `k` copies of that uniform probability. -/
def mist (a : ℝ) (k : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  (mean a)^[k] f

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Blur
