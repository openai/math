module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ReverseAge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReversePlaces
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RankAPI
public import OAI.NumberTheory.Langlands.PNT.Primes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Maximal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Valid.ReverseValid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Rank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Depth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReverseWindow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReverseSharp

/-!
## Emitter tape estimates by reduction to primal tape theory
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

variable [rv : Arith.ReversalAPI] [rp : HaveReversePlaces]
include rv rp

lemma Valid.has_primal [Full R] (ht : t.Valid) :
    ∃ (S : Arith) (r : Reversal R S) (Q : PrimePlaces S),
      Full S ∧ (t.rev r Q).Valid ∧ ∀ p, r.Reflects (P.place p) (Q.place p) := by
  obtain ⟨S, ⟨r⟩⟩ := R.exists_reversal
  obtain ⟨Q,h,v⟩ := P.exists_reverse r
  exact ⟨S, r, Q, r.full, ht.rev_valid (v ht.places) h, h⟩

public lemma via_rank [PNT.PrimeTheorem] [HaveTapeRank] : RankAPI := by
  constructor
  intro R _ P L t ht
  obtain ⟨S,r,Q,full,v,_⟩ := ht.has_primal
  refine ht.rankLaws_of_eval fun s hd w hw => ?_
  rw [eval_rank_link r Q, v.rank hw]
  change _ - rk (s.inf fun i => ((t.rev r Q).evG i w).ker) = _
  rw [v.rank_ev_inf hw s (fun i => i) hd, rev_mult, ← mul_sub]
  rcases le_total w (∑ B ∈ s, B.mass) with h|h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), sub_sub_cancel]

open Reversal.Reflects

public lemma via_depth [HaveTapeDepth] : DepthAPI := by
  constructor
  intro R _ P L t ht
  obtain ⟨S,r,Q,full,v,h⟩ := ht.has_primal
  refine ht.depth_of_upper fun p B u w le =>
    ((h p).capturesLoss_map (t.S B w) (t.S B u)
      (ht.sharp p B le).generic (upper_nonneg B p (sub_nonneg.mpr le))).mp
      (v.depth.capture trivial B le)

public lemma via_age [HaveTapeDepth] : AgeAPI := by
  constructor
  intro R _ P L t ht p B u w le s step a b win δ dep C sub band ag
  obtain ⟨S,r,Q,full,v,h⟩ := ht.has_primal
  have pos := C.pos.trans_le ag
  let D : Box L := ⟨B.band, min (B.age-s-2*δ) B.age, lt_min pos B.pos⟩
  have db : D ≤ B := ⟨le_rfl, min_le_right ..⟩
  have cd : C ≤ D := ⟨sub.1, le_min ag sub.2⟩
  rw [← ht.res_resR p u db cd]
  refine (Mor.range_seq_le ..).trans ?_
  rw [← (h p).windowCut_le_windowCut (add_neg_cancel a) (add_neg_cancel b) (t.S B u),
    ← windowMap_ker (A := t.S B w), ← windowMap_ker (A := t.S D u), windowMap_map, windowMap_map]
  have k := (v.depth.age (p := p) trivial B le step (neg_le_neg win) (δ := δ)
    (by rwa [neg_sub_neg])).2.2.2
  rw [Tape.ageTail, dite_eq_left pos] at k
  exact k

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
