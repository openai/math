module

public import OAI.NumberTheory.Langlands.BlochKato.World.FiresAPI
import OAI.NumberTheory.Langlands.BlochKato.World.Bellows.Bonfire
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.MarkLaw
import OAI.NumberTheory.Langlands.Digit.Closure
import OAI.NumberTheory.Langlands.EN.EmitterClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.SensorAPI.SensorClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.WindPayAPI.WindPayClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.GraphZeroAPI.GraphZeroClosure
import OAI.NumberTheory.Langlands.Port.PortObserveClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadKit.ReadKitClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.SlotLossAPI.SlotLossClosure
import OAI.NumberTheory.Langlands.LMS.JClosure
import OAI.NumberTheory.Langlands.BlochKato.Air.AirClosure
import OAI.NumberTheory.Langlands.BlochKato.ReplicationClosure

/-!
# Firing closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections GaloisReciprocity

theorem firesAPI : FiresAPI := by
  have := Digit.api
  have := EN.emHeatTheorem
  have := Passive.SensorAPI.proved
  have := Winding.WindPayAPI.proved
  have := Winding.GraphZeroAPI.proved
  have := Port.observe
  have := Arith.ReadKit.proved
  have := Price.SlotLossAPI.proved
  have := LMS.jTheory.{0}
  have := Air.api
  have := stabilizeAPI
  have := Arith.haveGroupingKit
  apply Bellows.fires_of Arith.HaveGroupingKit.grouping
  intro _ E _ _ T N g M good valid Y Z hz r
  exact ⟨Winding.mark_clear g r, Winding.mark_law g r valid.rate_eq hz⟩

end OAI.NumberTheory.Langlands.BlochKato.World
