module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PortableRepairAPI.RepairAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Repair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Engine.EngineClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceBridgeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECRetAPI.ECRetClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompleteAPI.FormCompleteClosure
import OAI.NumberTheory.Langlands.Base.Refuge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PortableRepairAPI.proved : PortableRepairAPI := by
  have := Engine.proved
  have := PlaceBridgeAPI.proved
  have := ECRetAPI.proved
  have := FormCompleteAPI.proved
  have := LimitsAPI.proved
  have := DiagonalAPI.proved
  have := Base.HaveRefuge.of_limits
  have := Base.HaveRefuge.home
  exact repair

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability
