module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Haberdash
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.MountAssembly
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.Base.HaveHome
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.PriceClosureDistantMass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MinClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.LimitSpecClosure
import OAI.NumberTheory.Langlands.Win.WinRoomProof
import OAI.NumberTheory.Langlands.Search.HeatProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.RealizationClosure
import OAI.NumberTheory.Langlands.PNT.ClosureChebotarev
import OAI.NumberTheory.Langlands.Search.LowerClosure
import OAI.NumberTheory.Langlands.Search.UpperClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Scout
import OAI.NumberTheory.Langlands.Search.BasicCompartment.Threshold
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.CompartmentClosure

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands

theorem haberdash : HaberdashAPI := by
  let := boxBranchAPI
  let := Arith.haveGroupingKit
  let := Base.haveHome
  let := distantMassAPI
  let := Arith.HaveTiltTrick.proved
  let := Arith.haveMinimize
  let := GLift.compartmentAPI
  let := Arith.GoodModelAPI.proved
  let := Arith.LimitSpecAPI.proved
  let := Win.roomAPI
  let := Search.heatResults
  let := Pave.closure
  let := PNT.chebotarev
  let := Search.lowerResults
  let := Search.upperResults
  let := Arith.ChargeTensorAPI.proved
  let := scoutTheory
  exact haberdashAPI Search.BasicCompartment.threshold

theorem mounted : MountAPI := by
  let := haberdash
  exact HaberdashAPI.mountAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
