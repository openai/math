module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.EarlyEnergyTheory.EarlyEnergyAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Aurora
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Scout
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.FirstTests
import OAI.NumberTheory.Langlands.Win.WinRoomProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.EnergizationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveHorizonFrob

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

theorem earlyEnergyTheory : EarlyEnergyTheory := by
  have := scoutTheory
  have := Price.firstTests
  have := Win.roomAPI
  have := Arith.HaveCanSpec.proved
  have := Arith.HaveTiltTrick.proved
  have := Arith.haveGroupingKit
  have := Arith.EvalRank.proved
  have := epochTheory
  have := Packet.energization
  have := haveHorizonFrob
  exact aurora

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
