module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompassAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Compass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Recut.Engine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ThawAPI.ThawClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TileAPI.TileClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PowerAPI.PowerClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.SpecAPI.Deliver
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceBridgeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.CategoryTheory.Langlands.Closure
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichAPI.RichClosure
import OAI.NumberTheory.Langlands.Law.InkAPI.InkClosure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands

public theorem CompassAPI.proved : CompassAPI := by
  have := ThawAPI.proved
  have := TileAPI.proved
  have := PowerAPI.proved
  have := Map.SpecAPI.proved
  have := GoodModelAPI.proved
  have := PlaceBridgeAPI.proved
  have := LimitsAPI.proved
  have := DiagonalAPI.proved
  have := EvalSimplex.proved
  have := SlopeTensor.proved
  have := exRegAPI
  have := Recut.Engine.raw
  have := RichAPI.proved
  have := Law.InkAPI.proved
  exact compass_of_tilt (fun R _ => tilt_of_air R)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
