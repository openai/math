module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TileAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Letters
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PowerAPI.PowerClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem TileAPI.proved : TileAPI := by
  exact @TileAPI.raw PowerAPI.proved LimitsAPI.proved DiagonalAPI.proved

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
