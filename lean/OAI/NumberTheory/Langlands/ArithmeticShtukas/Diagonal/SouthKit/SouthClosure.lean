module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South.Finish
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeDepth.Depth
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureContacts
import OAI.NumberTheory.Langlands.FundamentalCurve.SurfaceContactClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ProductClosureSecants
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompactRead.CompactRead
import OAI.NumberTheory.Langlands.FundamentalCurve.WindowCore.WindowClosureCore
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveDiagActual.DiagActual

/-! Closure of calibration by the meridian. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open ArithmeticIntersections Arith FundamentalCurve

attribute [local instance]
  HaveCanSpec.proved ChamberGrade.proved EvalRank.proved RedSpTensor.proved
  HaveTapeDepth.proved
  HaveMixed.proved BandContactAPI.proved SecantAPI.proved
  HaveCompactRead.proved WindowCore.proved HaveDiagActual.proved

public theorem SouthKit.proved : SouthKit := by
  exact South.finish

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
