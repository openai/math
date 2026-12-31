module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color.ColorReverse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Priced
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
## Reversing colors to labels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

open Reversal _root_.MeasureTheory

namespace Color.Valid

variable {F : GField} {c : t.Color F} (hc : c.Valid)
  {S : Arith} (r : Reversal R S) (Q : PrimePlaces S)

include hc

lemma rev_valid : (c.rev r Q).Valid where
  inter _ _ _ _ _ _ := by
    rw [rev_cell, rev_cell, rev_cell, Set.compl_inter, hc.union, cut_sup]
  rank _ _ s hs := by
    rw [rev_cell, rank_cut, hc.rank, rev_S, rank_bundle, measureReal_compl hs]
    simp [Bundle.rank]
    ring
  res w s h _ := by
    rw [Mor.push_le_iff, rev_cell, rev_cell, rev_resG, ← cut_push, cut_le_cut]
    exact hc.res w _ h
  rad B u w s _ h _ := by
    rw [Mor.push_le_iff, rev_cell, rev_cell, rev_radSG, ← cut_push, cut_le_cut]
    exact hc.rad _ B _ h

lemma rev_priced : (c.rev r Q).Priced F where
  rational B w s := (r.rational_cut (t.S B w) _).mpr (hc.rational B w _)
  price B w s := by
    rw [rev_cell, compl_compl]
    simp only [rev_S]
    rw [d_cut, deg_bundle, rev_mult,
      ← EReal.coe_toReal ((t.S B w).d_ne_top (c.cell ..))
        (Bundle.d_ne_bot.mpr (hc.rational B w s)), ← EReal.coe_sub, EReal.toReal_coe]
    linarith only [hc.price B w s]

end Color.Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
