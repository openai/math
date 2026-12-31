module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Gates
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Each
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Fund
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.AscendsClosure

/-! Lane 4 -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete

variable [Zenith]

public theorem eventually_public : ∀ᶠ t in season, t.Each Estate.Public := by
  filter_upwards [eventually_funded, eventually_ascends] with t h u
  exact fun p b e => (h p b e).present (u p b e)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
