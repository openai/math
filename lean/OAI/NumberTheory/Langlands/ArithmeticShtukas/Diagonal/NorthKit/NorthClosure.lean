module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North.Horizon
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSampleAPI.Sample
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveDiagActual.DiagActual
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.LatticeModifications.AirportClosure
import OAI.NumberTheory.Langlands.OC.GlobalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSunClosure

/-! Closure of reference: actual horizon. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open ArithmeticIntersections.Arith FundamentalCurve

public theorem NorthKit.proved : NorthKit := by
  have := OC.pathAPI
  have := HaveCanSpec.proved
  have := haveSys
  have := North.horizon SlopeTensor.proved _root_.OAI.NumberTheory.Langlands.LatticeModifications.airportAPI
  have := EvalRank.proved
  have := LevelSampleAPI.proved
  have := HaveDiagActual.proved
  have := ActiveAPI.proved
  exact North.north

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
