module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Gates
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Each
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Budget
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Friends

/-! Lane 3 -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete

variable [Zenith]

public theorem eventually_funded : ∀ᶠ t in season, t.Each Estate.Funded := by
  filter_upwards [eventually_budgeted, coincides] with t h c
  exact fun p b e => (h p b e).funded (c p b e)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
