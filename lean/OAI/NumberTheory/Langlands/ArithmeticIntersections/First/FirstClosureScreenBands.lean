module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.ScreenBandsAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.ScreenBandsProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.PairAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Fire
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Width
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands

theorem screenBandsAPI : ScreenBandsAPI := by
  let := fire
  let := pairAPI
  let := widthTheory
  let := boxBranchAPI
  let := Arith.haveGroupingKit
  exact bands_of_price

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
