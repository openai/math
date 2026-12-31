module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.JoinAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Jump
import OAI.ArithmeticGeometry.Langlands.FuelClosureCompatCallAPI

/-! Closure for the joined energy theorem. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open ArithmeticGeometry.Langlands

universe u

theorem JoinTheory.proved : JoinTheory.{u} := by
  have := compatCallAPI.{u}
  exact JoinTheory.of_call

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
