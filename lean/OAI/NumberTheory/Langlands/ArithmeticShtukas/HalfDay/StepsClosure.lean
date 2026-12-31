module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Each
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Ascend

import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.JourneyClosure

/-!
# Steps at Estate

Steps lane (input to Noon Budget).
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete
variable [Zenith]

namespace HalfDay

theorem eventually_steps : ∀ᶠ t in season, t.Each Estate.Steps := by
  filter_upwards [eventually_journey] with t j p b e
  exact (j p b e).1

end HalfDay
end OAI.NumberTheory.Langlands.ArithmeticShtukas
