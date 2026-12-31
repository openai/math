module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.RawPG.RawPG
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.RawXPG.RawPG
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.PGProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.TriClosure
import OAI.NumberTheory.Langlands.Tensor.ScoresClosure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

public theorem rawXPG : RawXPG := by
  let := Tensor.scoreAPI
  let := volXAPI
  exact proveRawXPG

public theorem rawPG : RawPG := by
  let := rawXPG
  exact proveRawPG

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
