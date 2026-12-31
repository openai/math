module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentAPI.DescentAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CommonProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ClearSplitAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SeedTransfer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tails
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pricing
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireAttain

/-!
# Putting together clear descent and splitting

This assembles under the API assumptions from their respective chapters.
See separate closure wrappers.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open MeasureTheory.Langlands

theorem wireAttainAPI_of [DescentAPI] [LimitsAPI] [DiagonalAPI] : WireAttainAPI where
  wires h := by
    obtain ⟨_, ec⟩ := h.1
    have := ec.full
    exact (DescentAPI.cuts h).wires_attained h.commonSpectators

theorem clearAttainAPI_of [ChargeTensorAPI] [HaveTiltTrick] [WireAttainAPI] :
    ClearAttainAPI where
  descend h := by
    intro _ _ hY _ hc
    obtain ⟨_, ec⟩ := h.1
    have := ec.full
    have := WireAttainAPI.wires h
    exact h.pricing.clear_descend hY hc

attribute [local instance 90] polishSpace_of_lc

theorem clearSplitAPI_of [ChargeTensorAPI] [HaveTiltTrick] [WireAttainAPI]
    [HullAPI] [Elim.SeedAPI] [LimitsAPI] [DiagonalAPI] : ClearSplitAPI where
  splits h := by
    intro _ _ _ _ _ _ _ _ _ _ _ hp hc
    obtain ⟨_, ec⟩ := h.1
    have := ec.full
    have := WireAttainAPI.wires h
    refine clearSplits_of_fresh h.pricing (pricing_freshDescent _ h) h ?_ hp hc
    exact h.sample (S := h.pricing.clear.sys) (fun X => neutral_mass X) _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
