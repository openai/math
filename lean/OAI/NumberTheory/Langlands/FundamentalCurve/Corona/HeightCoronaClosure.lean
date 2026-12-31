module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Corona.Solar
public import OAI.NumberTheory.Langlands.ED.Standard
import OAI.NumberTheory.Langlands.FundamentalCurve.Corona.Assembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Resolutions.ResolutionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Extension.ChapterModel
import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee.API.Apogee
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PassLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompleteAPI.FormCompleteClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.LimitSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceBridgeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.InterpolationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveFormCompletion.ExistenceClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.FundamentalCurve.HeightClosureSlotConclusion
import OAI.NumberTheory.Langlands.FundamentalCurve.ActionAPI

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Corona

open ArithmeticIntersections Arith ED

open scoped Standard

public theorem daylight : Conclusion := by
  have := Resolutions.proved
  have := HaveFormCompletion.proved
  have := BasedLifts.proved
  have := BasedUniqueAPI.proved
  have := BasedTestAPI.proved
  have := LimitsAPI.proved
  have := DiagonalAPI.proved
  have := FormCompleteAPI.proved
  have := PlaceBridgeAPI.proved
  have := LimitSpecAPI.proved
  have := OptimizationAPI.proved
  have := TapeMap.PhaseAPI.proved
  have := TapeMap.CoreMapAPI.proved
  have := Transform.Apogee.API.proved
  have := heightAPI
  apply conclusion
  · exact slotConclusion
  · intro _ _ _ _ _ l
    exact l.ambient
  · intro _ _ _ _ D c
    exact Extension.exists_any_valid D c

end OAI.NumberTheory.Langlands.FundamentalCurve.Corona
