module

public import Mathlib.Analysis.Complex.SqrtDeriv


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec

/-- The parameterization of the chart. -/
def chartPhi (t : ℂ) : ℂ :=
  t - 1 + Complex.sqrt (1 + t) - (Real.sqrt 2 : ℝ)

/-- Open right chart O. -/
def rightChart : Set ℂ :=
  chartPhi '' {t | 1/2 < t.re}

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec
