module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.CoreAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.PhaseAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.DescentAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.InterpolationProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.SlotProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECClosure.SaturationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReflectionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI.EvalMPClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure

/-!
# Closure: Tape persistence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

attribute [local instance]
  Arith.ECClosure.hullAPI Arith.EvalMPAPI.proved Arith.HaveCanSpec.proved
  Arith.HaveTiltTrick.proved slotInput Arith.ReflectionAPI.proved

theorem CoreMapAPI.proved : CoreMapAPI := by
  exact TapeMap.core

theorem PhaseAPI.proved : PhaseAPI := by
  exact phase

theorem MotionAPI.proved : MotionAPI := by
  have := PhaseAPI.proved
  infer_instance

theorem LabelAPI.proved : LabelAPI := by
  have := PhaseAPI.proved
  infer_instance

theorem DescentAPI.proved : DescentAPI := by
  exact descent

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap
