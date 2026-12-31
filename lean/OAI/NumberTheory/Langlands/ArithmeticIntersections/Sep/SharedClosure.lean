module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Spine.SharedAPI
import OAI.NumberTheory.Langlands.LMS.CompletionExists
import OAI.NumberTheory.Langlands.LMS.TitsClosure
import OAI.NumberTheory.Langlands.LMS.HullClosure
import OAI.NumberTheory.Langlands.LMS.MixedMaxClosure
import OAI.NumberTheory.Langlands.LMS.SyncClosure
import OAI.NumberTheory.Langlands.OC.InputClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Closure
import OAI.ArithmeticGeometry.Langlands.ArithmeticIntersections.ShuffleClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.TriClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.ClosureRawPG
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.ClosureSeedAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.APIClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.CompareClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Budget
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Schedule
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Make
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.KitClosure
import OAI.NumberTheory.Langlands.Charts.Volume.RecoveryClosure

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

theorem spine : Spine := by
  let := costAPI
  let := costComparisonAPI
  let := volAPI
  let := symAPI
  let := symBridgeAPI
  let := forkKit
  exact ⟨assaySupply, costAPI, costComparisonAPI, volAPI, rawPG,
    symAPI, symBridgeAPI, seedAPI, flagAPI, proveRouteAPI Charts.Volume.hasRealization,
    Schedule.prove, decorKit, OC.fromInput, Linearize.linearizeAPI,
    LMS.completionTheory, LMS.titsTheory, LMS.hullTheory, LMS.haveSync, LMS.haveMixedMax⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
