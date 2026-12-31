module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.API
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.CalibrationTheory.Closure
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.ExtractionAPI.ExtractionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord.Proof
import OAI.NumberTheory.Langlands.Recording.FlexProof
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Split.Closure
import OAI.NumberTheory.Langlands.Recording.HasDotPerm.DotPermClosure
import OAI.NumberTheory.Langlands.Recording.HasShear

/-! Calibration closure independent of curve development.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open ArithmeticIntersections

open Recording

theorem CalibrationTheory.closed : CalibrationTheory := by
  have := HasDotPerm.proved.{0}
  have := HasShear.proved
  have := flex_of_split Split.existence
  have := MatchRecord.law
  have := ExtractionAPI.proved
  exact CalibrationTheory.proved

