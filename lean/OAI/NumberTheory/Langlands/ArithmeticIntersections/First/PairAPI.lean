module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.PlateAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.MountBridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.FirstClosureMount
import OAI.Geometry.Langlands.RecognitionClosure
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Scout
import OAI.NumberTheory.Langlands.PNT.ClosureChebotarev
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.Base.HaveHome

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands Geometry.Langlands

theorem pairAPI : PairAPI := by
  let := mounted
  let := recognitionAPI.{0}
  let := boxBranchAPI
  let := scoutTheory
  let := PNT.chebotarev
  let := Arith.haveGroupingKit
  let := Base.haveHome
  exact pair_of_mount

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
