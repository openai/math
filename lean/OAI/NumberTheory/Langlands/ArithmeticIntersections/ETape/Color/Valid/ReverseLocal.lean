module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ReversalLocalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReverseWindow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ReverseCross
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.Matches.ReversalEvalGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank

/-!
## Reversal of color locality
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

namespace Color.Valid

open Reversal.Reflects

variable {S : Arith} {Q : PrimePlaces S} {r : Reversal R S} {F : GField}
  {x : t.Color F} {p : Nat.Primes}
  (hx : x.Valid) (ht : t.Valid) (hq : Q.Valid)
  (hr : r.Reflects (P.place p) (Q.place p))

include hx ht hq

lemma rev_spCell {a b c d} (had : a + d = 0) (hbc : b + c = 0) (B w s) :
    (x.rev r Q).spCell p B w c d s =
      hr.windowCut had hbc (t.S B w) (x.spCell p B w a b sᶜ) := by
  have : (P.spec p).Good := ht.places.spec trivial
  have : (Q.spec p).Good := hq.spec trivial
  have g := hr.windowCut_sp (P.spec p) had hbc (t.S B w) (x.cell B w sᶜ)
  have rat := (r.rational_cut (t.S B w) _).mpr (hx.rational B w sᶜ)
  rw [(hr.spec _).sp_eq_spRat _ _ rat, ← (Q.spec p).sp_eq_spRat _ _ rat] at g
  exact g.symm

lemma local_of_match {h : P.Eval p → F.G} {h' : Q.Eval p → F.G}
    (hl : x.LocalAt p h) (he : ∀ f, ∃ e, hr.Matches e f ∧ h e = h' f) :
    (x.rev r Q).LocalAt p h' where
  disjoint B w c d s hcd _ := by
    rw [hx.rev_spCell ht hq hr (neg_add_cancel d) (neg_add_cancel c),
      hx.rev_spCell ht hq hr (neg_add_cancel d) (neg_add_cancel c), ← windowCut_sup,
      hl.spans _ _ _ (neg_le_neg hcd), windowCut_top]
  cross {j B C} w {c d s} f hc _ := by
    obtain ⟨e, m, em⟩ := he f
    have ad := neg_add_cancel d
    have bc := neg_add_cancel c
    dsimp only
    rw [← sub_eq_zero, ← f.gap_eq ((Q.place p).isLocal_reduce ..),
      hx.rev_spCell ht hq hr ad bc, hx.rev_spCell ht hq hr ad bc,
      ht.reverse_cross hr ad bc hc, windowMap_push, m.gap_windowCut,
      ← e.gap_gc ((P.place p).isLocal_reduce ..) ((P.place p).isLocal_reduce ..),
      e.gap_eq ((P.place p).isLocal_reduce ..), sub_eq_zero, ← em]
    exact hl.cross w (sᶜ) e (reflect_cross ad bc hc)

end Color.Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
