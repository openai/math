module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set

namespace BSD.P1

/-- Shape interval of an enlarged band, in log coordinates. -/
def bandSet (θ : ℝ) : Set ℝ :=
  Ioo (Real.log (1 - θ)) (Real.log (3 / 2 + θ))

def unitBand {G : Type*} (θ t : ℝ) (g : G) : G → ℝ → ℝ :=
  Set.indicator {g} (fun _ x ↦
    (bandSet θ).indicator (fun y ↦ Real.exp (-y / 2)) (x - t))

/-- The unit Mellin factor `M_I(1-s)`, where `I` is the indicator of
`(1-θ, 3/2+θ)`. -/
def bandMellin (θ : ℝ) (s : ℂ) : ℂ :=
  ∫ x in bandSet θ, Complex.exp ((s - 1) * x)

end BSD.P1

end OAI.NumberTheory.BirchSwinnertonDyer
