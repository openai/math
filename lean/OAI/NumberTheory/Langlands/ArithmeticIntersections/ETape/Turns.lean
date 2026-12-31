module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ReversalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Valid.ReverseValid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color.Valid.ReverseLabel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars

/-!
## Reversal theorem
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

variable {S : Arith} {Q : PrimePlaces S} {r : Reversal R S}

theorem Valid.turns_of_complete [LengthComplete S.G]
    (ht : t.Valid) (hq : Q.Valid) (hr : ∀ p, r.Reflects (P.place p) (Q.place p)) :
    t.Turns r Q where
  valid := ht.rev_valid hq hr
  full := ht.rev_full r Q
  ev_epic := ht.rev_ev_epic r Q
  res_epic := ht.rev_res_epic r Q
  label hc := hc.rev_valid r Q
  priced hc := hc.rev_priced r Q
  kernel_bar hc _ hw B _ hs := by
    have hu := ht.rev_valid hq hr
    have hl := hc.rev_valid r Q
    rw [hl.kernel_fit hu hw (Box.bar_le_profile hs), hl.slot_bar_self hu,
      Color.rev_cell, compl_compl, rev_evG, r.cut_push]

theorem ReversalAPI.proved : ReversalAPI where
  turns := Valid.turns_of_complete

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
