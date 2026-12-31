module

public import OAI.NumberTheory.Langlands.Base.Rigidity.BraidRigidity
public import OAI.NumberTheory.Langlands.Valid
import OAI.NumberTheory.Langlands.FundamentalCurve.RigidAssembly
import OAI.NumberTheory.Langlands.FundamentalCurve.PrelimClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.RectClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLieSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.SceneAPI.Scene
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalPointKit
import OAI.NumberTheory.Langlands.BaseAmbient

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

attribute [local instance]
  prelimTheory rectangleTheory artinLevelAPI HaveLieSpectrum.proved SceneAPI.proved
  HaveTiltTrick.proved haveGroupingKit TotalOnKit.proved SlopeTensor.proved EvalPointKit.proved

public theorem _root_.OAI.NumberTheory.Langlands.Base.Rigidity.proved (B : Base) [B.Valid] : B.Rigidity := by
  exact rigidity B

end OAI.NumberTheory.Langlands.FundamentalCurve
