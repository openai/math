module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Gates
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Each
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Income
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Town
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.StepsClosure

/-! Lane 2 -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete

variable [Zenith]

public theorem eventually_budgeted : ∀ᶠ t in season, t.Each Estate.Budgeted := by
  filter_upwards [eventually_income, eventually_firm, eventually_steps] with t i f u
  exact fun p b e => (i p b e).budgeted (f p b e) (u p b e)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
