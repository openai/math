module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochAmplification.Amplification
import OAI.NumberTheory.Langlands.ArithmeticIntersections.AmpBase
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReflectionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SaturationFinal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PricingClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FlatIsoClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MegaClosure

/-! # Equal-width amplification closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Packet Arith

public theorem EpochAmplification.proved : EpochAmplification := by
  exact @epochAmplification_aux _ _ ReflectionAPI.proved HullAPI.proved
    stabilization flatIso HaveTiltTrick.proved refinableTheory

end OAI.NumberTheory.Langlands.ArithmeticIntersections
