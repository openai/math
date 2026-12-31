module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.PlateAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.CapstanAssembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.FirstClosureMount
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.PairAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Fire
import OAI.Geometry.Langlands.RecognitionClosure
import OAI.NumberTheory.Langlands.Win.WinRoomProof
import OAI.NumberTheory.Langlands.Arrows.AtlasPrismClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Read

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands Geometry.Langlands

theorem postAPI : PostAPI := by
  let := mounted
  let := pairAPI
  let := fire
  let := recognitionAPI.{0}
  let := Win.roomAPI
  let := Arrows.atlasPrismTheorem
  let := Arith.haveGroupingKit
  let := boxBranchAPI
  let := readTheory
  exact post_complete

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
