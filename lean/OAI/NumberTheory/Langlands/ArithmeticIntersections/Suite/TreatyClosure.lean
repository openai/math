module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Treaty
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Raw.Birth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.OpeningClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ConjugationOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSunClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure
import OAI.NumberTheory.Langlands.Base.DualityAPI.Duality
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.Base.WealthClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.PersistenceClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.TransportClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.HullProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Relay
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.SimultaneousTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Amplify.Close
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.CarryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.PaintClosure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite

open Arith Mixed Reel

public theorem treaty : Treaty := by
  have := haveGroupingKit
  refine ⟨haveSun, GoodModelAPI.proved, haveGroupingKit,
    Base.haveWealth, Base.DualityAPI.proved, @opening, ?_, ?_, ?_⟩
  · intro _ E _ T
    obtain ⟨_,_,_,_,hp,hs,hd,ha,hj⟩ := opening E T
    exact ⟨_,Raw.born hp hs hd ha hj⟩
  · have := Persistence.theory
    have := paintAPI
    have := RollingAPI.proved
    have := Finish.relayAPI
    have := Finish.hubTransferAPI
    have := Finish.spindleTransferAPI
    have := Marking.transportAPI
    have := haveSun
    have := EvalSimplex.proved
    have := Marking.hullAPI
    have := Amplify.Close.scaleAPI
    have := Amplify.Close.markAPI
    exact movement_proof
  · exact fun ⟨c⟩ => ⟨c.symm⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite
