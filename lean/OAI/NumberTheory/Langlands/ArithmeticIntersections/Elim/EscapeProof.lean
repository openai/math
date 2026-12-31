module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.EscapeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spectator.SpectatorAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltSeq.TiltTrickSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.CriterionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spectator.SpectatorPrice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.ZoneCompact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Harvest
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Bank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Trust
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Resources.ResourcesMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ChargeTensorNeutral

/-!
# Elimination: assembling
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open Arith

private theorem trust [HaveTiltTrick] [Spectator.PriceAPI]
    {O : Arith} [Full O] (r : Resources O) : Trust O where
  narrow x := x.narrow
  fits x _ a J h t := by
    refine x.fits ?_ a J h t
    obtain ⟨v, hv⟩ := (r.map x.strong).places
    have := HaveTiltTrick.ambient v hv
    have := ChargeTensorAPI.proved
    exact fun A _ hn => hn.ge_bonus_tRight A

public theorem escape_proof [Spectator.ModelAPI] [LimitsAPI] [DiagonalFamilyAPI]
    [HaveTiltTrick] [HaveTiltSeq] : EscapeAPI := by
  have := Spectator.priceAPI
  have := criterion
  have := DeviationAPI.proof
  constructor
  intro O _ _ r Z h
  have := trust r
  intro I
  exact Zone.escapes r (Zone.Portable.compact h.portable)
    (Zone.condition (h.refresh r) (Zone.Portable.cash r h.portable))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
