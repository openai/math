module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Viewpoint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ViewpointProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Readout
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.FeedClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure

/-!
# Viewpoint closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Finish

theorem viewpoint : Viewpoint := by
  let := readoutAPI
  cases feed
  let := Arith.HaveTiltTrick.proved
  exact Mixed.viewpoint

end Finish

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
