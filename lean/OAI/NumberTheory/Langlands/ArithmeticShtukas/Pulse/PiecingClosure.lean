module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Piecing.API
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair.Assembly
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair.Stitch
import OAI.NumberTheory.Langlands.Digit.PeriodClosure
import OAI.NumberTheory.Langlands.PlaceTower.LensClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.NarrowProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit

/-! Piecing, with upstream inputs activated. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open ArithmeticIntersections

theorem piecing : Piecing := by
  let := Digit.periodAPI
  let := PlaceTower.lensAPI
  let := Meters.NarrowProof.bounds
  let := Arith.haveGroupingKit
  constructor
  intro _ _ _ _ _ _ _ h _ e
  exact Pair.pieces Pair.patches h e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
