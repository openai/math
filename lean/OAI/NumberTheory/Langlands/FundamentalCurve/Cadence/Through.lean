module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cadence.Fold
import OAI.NumberTheory.Langlands.FundamentalCurve.Cadence.River
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LiftAPI.LiftClosure
import OAI.NumberTheory.Langlands.Serre.AbelClosure

/-! # Closing the general sweep results -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cadence

open ArithmeticIntersections Arith

public theorem sweepLaw : SweepLaw := by
  let := LiftAPI.proved
  exact SweepLaw.complete

public theorem synchrony : Synchrony := by
  let := RelAPI.proof
  exact Synchrony.complete

public theorem accord : Accord := by
  let := RelAPI.proof
  exact @Accord.complete _

end OAI.NumberTheory.Langlands.FundamentalCurve.Cadence
