module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Reverse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalBundle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReverseWindow

/-!
## Reversal of period and two-prime laws
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

open Reversal

variable {S : Arith} {Q : PrimePlaces S} {r : Reversal R S}
  {p : Nat.Primes} {B C : Box L}

lemma _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.bip_iso (r : Reversal R S)
    (A B C : R.Bundle) (f : Mor A.obj B.obj) (g : Mor A.obj C.obj)
    (hf : (bip.lift f g).IsIso) :
    (bip.desc (r.map A B f) (r.map A C g)).IsIso := by
  obtain ⟨i,hi,hi'⟩ := hf
  let x := bip.inl ≫ₐ i
  let y := bip.inr ≫ₐ i
  have xfg : x ≫ₐ bip.lift f g = bip.inl := by rw [Mor.seq_assoc, hi', Mor.seq_aid]
  have yfg : y ≫ₐ bip.lift f g = bip.inr := by rw [Mor.seq_assoc, hi', Mor.seq_aid]
  have xf : x ≫ₐ f = aid _ := by rw [← bip.lift_fst f g, ← Mor.seq_assoc, xfg]; simp
  have xg : x ≫ₐ g = 0 := by rw [← bip.lift_snd f g, ← Mor.seq_assoc, xfg]; simp
  have yf : y ≫ₐ f = 0 := by rw [← bip.lift_fst f g, ← Mor.seq_assoc, yfg]; simp
  have yg : y ≫ₐ g = aid _ := by rw [← bip.lift_snd f g, ← Mor.seq_assoc, yfg]; simp
  refine ⟨bip.lift (r.map B A x) (r.map C A y), ?_, ?_⟩
  · apply bip.ext_out <;> apply bip.ext_in <;>
      simp [← map_seq, xf, xg, yf, yg, map_zero, map_aid]
  · have e : (f ≫ₐ x) + (g ≫ₐ y) = aid _ := by
      rw [← bip.lift_desc, bip.desc_eta]; exact hi
    rw [bip.lift_desc, ← map_seq, ← map_seq, ← map_add, e, map_aid]

open Reversal.Reflects

lemma Laws.rev_period (ht : t.Laws) (hr : r.Reflects (P.place p) (Q.place p))
    {s x y h} (hh : 0 < h) {w a b}
    (hp : FBand.Partition s x y) (he : y - x = logPrime p) (hw : w = h * logPrime p)
    (hab : a ≤ b) :
    s.inf (fun I ↦ ((Q.reduce p a b).map ((t.rev r Q).ev ⟨I,h,hh⟩ w)).ker) = ⊥ := by
  let src (I : FBand L) := ((P.reduce p (-b) (-a)).map (t.ev ⟨I,h,hh⟩ w)).range
  have hs : s.sup src = ⊤ := ht.period hh hp he hw (neg_le_neg hab)
  have em (u : Finset (FBand L)) :
      hr.windowCut (neg_add_cancel b) (neg_add_cancel a) (t.T w) (u.sup src) =
        u.inf (fun I ↦ ((Q.reduce p a b).map ((t.rev r Q).ev ⟨I,h,hh⟩ w)).ker) := by
    classical
    induction u using Finset.induction with
    | empty => simp
    | @insert I u _ ih =>
      rw [Finset.sup_insert, Finset.inf_insert, ← ih, windowCut_sup]
      rw [rev_ev, ← hr.windowMap_map (neg_add_cancel b) (neg_add_cancel a), windowMap_ker]
  rw [← em, hs, windowCut_top]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
