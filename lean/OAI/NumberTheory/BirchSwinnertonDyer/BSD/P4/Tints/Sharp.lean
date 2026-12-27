module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HubImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GrayTint

/-! Existence of simultaneously strict unary gauges. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tints

theorem exists_sharp (C : Context) : ∃ d : Tints C, Sharp d := by
  exact sharp_from_palette C

theorem sharp_spot (C : Context) : (spot C).Sharp :=
  sharp_spot_of (exists_sharp C)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tints
