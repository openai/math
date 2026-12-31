module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tariff
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ChargeTensorNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic

/-!
# Pricing in ambient arithmetic
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable [ChargeTensorAPI] (R : Arith)

theorem pricing [Ambient R] : R.Pricing where
  win t Y X x r := by
    rw [wires_lcyl, wires_lcyl]
    exact (R.neutral_ofN Y).ge_bonus_tLeft (R.ofN X) (Degree.winTilt t x) (r * Real.exp t)

variable {R} [R.NeutralTensor]

theorem DescentScope.pricing [HaveTiltTrick] [R.Coherent] (h : R.DescentScope) :
    R.Pricing := by
  obtain ⟨_, ec⟩ := h.1
  have := ec.full
  obtain ⟨v, hv⟩ := h.2.1
  have := HaveTiltTrick.ambient v hv
  exact Arith.pricing R

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
