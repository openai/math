module

public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

noncomputable section

open Filter Topology

/-- Upper right Dini derivative at zero is ≤ b. -/
def Dini (f : ℝ → ℝ) (b : ℝ) : Prop :=
  ∀ c : ℝ, b < c → ∀ᶠ t in 𝓝[>] (0 : ℝ), (f t - f 0) / t ≤ c

end
end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
