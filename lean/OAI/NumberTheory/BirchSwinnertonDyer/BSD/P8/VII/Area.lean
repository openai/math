module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SurfaceAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PeriodAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star.Measure

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

/-- Numerical real period (branching-star computation). -/
theorem area : J.period ∈ Set.Ioo 9.178133360515 9.178133360516 := by
  exact Star.area

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
