module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ChamberTerminal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthAPI

import OAI.NumberTheory.Langlands.CutsGap

/-! Slot travel at its designated prime. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid

open Arith Place
open scoped Ac

variable [RankQuotients.{0}] {R : Arith} {P : PrimePlaces R} {L : ℝ}
    {t : Tape P L} (ht : t.Valid) {p} (hp : p ∈ t.uses) (e : (P.place p).Eval)
    (B : Box L) {w u : ℝ} (le : w ≤ u)

noncomputable abbrev _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.slotArrow
    (t : Tape P L) (p : Nat.Primes) (B : Box L) (w u : ℝ) :
    Mor (t.S B w).inB (t.S B u).inB :=
  t.radS p B w u

include ht hp le

theorem lower_zero {d} (hd : 0 ≤ d) (h : d ≤ B.lowerDepth p (u-w)) :
    (e.chamber (-d) 0).map (t.slotArrow p B w u) ⊤ = ⊥ := by
  have z := ht.lower B hp le (a := -d) (b := 0) (by linarith) (by linarith)
  rw [← (e.Q ..).app_top, ← (e.Q ..).app_map, ← (e.Q ..).app_bot]
  apply congrArg
  change (((P.place p).reduce (-d) 0).map (t.radS p B w u)).push ⊤ = ⊥
  rw [z, Mor.zero_push]

variable [HaveTapeDepth] [LengthComplete R.G]

private theorem slot_cork {d} (h : B.upperDepth p (u-w) ≤ d) :
    (e.chamber (-d) 0).len (⊤ : (e.chamber (-d) 0).pred (t.S B u).inB) -
      (e.chamber (-d) 0).len ((e.chamber (-d) 0).map (t.slotArrow p B w u) ⊤) =
      t.mult * B.moment * (u - w) := by
  have eq :
      (e.chamber (-d) 0).len (⊤ : (e.chamber (-d) 0).pred (t.S B u).inB) =
      (e.chamber (-d) 0).len (⊤ : (e.chamber (-d) 0).pred (t.S B w).inB) := by
    rw [e.chamber_top, e.chamber_top]
    change _ * (t.S B u).rank = _ * (t.S B w).rank
    rw [ht.rankS, ht.rankS]
  rw [eq, (e.chamber (-d) 0).len.add (t.slotArrow p B w u) ⊤, top_inf_eq,
    add_sub_cancel_right, ← (e.Q ..).app_bot, ← (e.Q ..).app_pre, RankQuot.len_app]
  change e.len (((t.radSR p p B w u (-d) 0).pull ⊥).obj) = _
  rw [Mor.pull_bot]
  exact ht.depth.len_ker hp e B le (by simpa)

theorem slot_mark_upper [ChamberGrade] (d) :
    e.mark (-d) 0 (B.upperDepth p (u-w)) _ ≤
      (e.chamber (-d) 0).map (t.slotArrow p B w u) ⊤ := by
  rcases le_total (B.upperDepth p (u-w)) d with h|h
  · let s := max (min d (B.upperDepth p (u-w))) 0
    obtain ⟨i⟩ := e.segment d (B.upperDepth p (u-w))
    have m := i.colen ((e.chamber (-s) 0).map (t.slotArrow p B w u) ⊤)
    rw [i.map, i.top, ht.slot_cork hp e B le (d := s)
      ((le_min h le_rfl).trans (le_max_left ..)),
      ← ht.slot_cork hp e B le h] at m
    exact sup_eq_left.mp ((e.chamber (-d) 0).strict.eq_of_le le_sup_left
      (sub_right_inj.mp m).le).symm
  rcases le_total d 0 with hd|hd
  · have z (A) : (⊥ : (e.chamber (-d) 0).pred A) = ⊤ :=
      (e.chamber (-d) 0).strict.eq_of_le bot_le (by
        rw [RawPP.Length.bot, e.chamber_top, width, zero_sub, neg_neg, max_eq_right hd, zero_mul])
    exact le_top.trans ((z _).symm.trans_le bot_le)
  · rw [e.mark_eq_bot _ _ (by simpa [width, max_eq_left hd]), PP.Mark.bot_apply]
    exact bot_le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
