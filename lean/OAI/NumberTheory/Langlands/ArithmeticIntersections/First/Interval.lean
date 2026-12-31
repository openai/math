module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.IntervalTheorem.BandTheorem
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.IntervalProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.FirstClosureScreenBands
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.FirstClosureAccess
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveBase
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSunClosure

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

theorem interval_theorem : IntervalTheorem := by
  let := screenBandsAPI
  let := access
  let := Arith.haveSun
  exact interval_of_access

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
