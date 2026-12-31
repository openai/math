module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.AssemblyAPI.AssemblyAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.WeaveProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.FeedClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.FirstClosureLaunchAPI
import OAI.NumberTheory.Langlands.Base.ConstPathsAPI.Paths
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Relay
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Gate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.TransportClosure
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.HighResult
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Result
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ProjectionTrial
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Line
import OAI.NumberTheory.Langlands.Rack.TransferClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.HullProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Amplify.Close

/-!
# Assembly closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Finish

open ArithmeticGeometry.Langlands

theorem assemblyAPI : AssemblyAPI := by
  cases feed
  let := First.launchAPI
  let := Base.ConstPathsAPI.proved
  let := trialTransfer
  let := gateAPI
  let := Marking.transportAPI
  let := boxBranchAPI
  let := highAPI
  let := stairAPI
  let := Arith.EvalRank.proved
  let := withLine
  let := Rack.natTransferWorks.{0,0}
  let := trialProject
  let := Marking.hullAPI
  let := Amplify.Close.trialAverage
  constructor
  intro _ B _ T C o D P m hd
  have := hd.lift
  have := hd.mirror
  obtain ⟨M,h⟩ := First.LaunchAPI.machine D.lift D.screen hd.screen
  exact weaveProof hd h

end Finish

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
