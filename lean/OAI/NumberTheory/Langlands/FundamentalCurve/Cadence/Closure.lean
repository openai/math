module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cadence.Chord
public import OAI.NumberTheory.Langlands.ED.Closure
import OAI.NumberTheory.Langlands.FundamentalCurve.Cadence.Prelude
import OAI.NumberTheory.Langlands.ED.PencilClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Cadence.Play
import OAI.NumberTheory.Langlands.FundamentalCurve.Cadence.Through
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.VerticalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Voice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ProvisionAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ActionAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure

/-! # Closing Cadence -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cadence

open ArithmeticIntersections Arith ED
open scoped ED.Standard

public theorem limitMotions : LimitMotions := by
  let := LimitsAPI.proved
  let := ProvisionAPI.proof
  exact @LimitMotions.complete _ _ sweepLaw synchrony

public theorem liftSequence : LiftSequence := by
  let := pencilExtension.{0}
  let := DeviationAPI.proof
  let := ProvisionAPI.proof
  let := heightAPI
  let := RelAPI.proof
  let := BasedLifts.proved
  let := BasedTestAPI.proved
  let := BasedUniqueAPI.proved
  exact @LiftSequence.complete _ _ _ _ _ _ _ _ _ _
    Garden.verticalRenewal (Garden.slope_concentration Unit) limitMotions

end OAI.NumberTheory.Langlands.FundamentalCurve.Cadence
