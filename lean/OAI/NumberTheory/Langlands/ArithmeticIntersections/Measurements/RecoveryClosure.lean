module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Recovery.RecoveryText
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Recovery.RecoveryTextProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RealizationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Recover
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist.Sprinkle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist.CableProof
import OAI.NumberTheory.Langlands.Separation.NormalProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.EscapeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalFamilyAPI.DiagonalFamilyClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceBridgeClosure

/-! # Closure: Recovery of charges -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Arith

theorem RecoveryAPI.proved : RecoveryAPI := by
  have := LimitsAPI.proved
  have := DiagonalFamilyAPI.proved
  have := Elim.escapeAPI
  exact Measurements.recover
    (Mist.dampens (Mist.CanSample.of_cable Mist.hasCable) Separation.normalAPI)

theorem Recovery.recovery_of_charges : Recovery.RecoveryOfCharges := by
  have := PlaceBridgeAPI.proved
  have := LimitsAPI.proved
  have := realizationAPI
  have := RecoveryAPI.proved
  exact Recovery.recovery_text

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
