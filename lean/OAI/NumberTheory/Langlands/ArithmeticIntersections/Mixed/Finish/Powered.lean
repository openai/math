module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Powered
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.PoweredProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveHorizonFrob
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochAmplification.AmpClosure

/-!
# Powered closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Finish

theorem poweredAPI : PoweredAPI := by
  let := Arith.HaveCanSpec.proved
  let := Arith.haveGroupingKit
  let := haveHorizonFrob
  let := EpochAmplification.proved
  exact Mixed.poweredAPI

end Finish

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
