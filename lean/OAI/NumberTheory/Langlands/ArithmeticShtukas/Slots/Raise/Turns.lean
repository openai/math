module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Cuts
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.FlagLift
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.ShiftPair
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Radial
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.ExactFee
import Mathlib.Tactic.Linarith

/-!
# Raised radix

Various compatibilities, reach at an endpoint, range at origin.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

open Filter Topology
variable [Serre.Available.{0}] [Brew]
variable {I : Type} {U : UFrame I} {B : Cloud}
local notation "E" => U.brew (fun _ => B)
local notation "K" => Wires.coeff (Cloud.W E)
local notation "Δ" => Wires.Delay (Cloud.W E)
variable {D : DiskChart} {G : Pod.Gens B D} {S : Seed U G}

namespace Kit
variable [B.Central] (k : Kit S)
variable {c q a b l s : ℝ} {w w' : Wave D I}

lemma rRad (hw : High w c) (hs : 0 ≤ s) (ha : 0 < a) :
    Raised (k.A c a) (k.A c a) (-(c*s)) (S.rad w s a) (k.rad c w s a) := by
  apply (k.flag hw ha).rad _ (S.rad w s)
  · exact fun _ hl h => k.h.cut_rad w hs hl h
  · intro l hl
    rw [← mul_sub]
    exact k.h.rad_delay hw.pos hw.deep hs hl
  · intro l b hb hl
    exact ⟨_, k.h.ins_rad w hs hb hl, k.plain_range w hb hl⟩

lemma cut_rad (hw : High w c) (hs : 0 ≤ s) (hb : 0 < b) (ha : b ≤ a) :
    k.cut c w a b ≫ₐ k.rad c w s b = k.rad c w s a ≫ₐ k.cut c w a b :=
  ((k.rCut hw hb ha).seq (k.rRad hw hs hb)).compare
    ((k.rRad hw hs (hb.trans_le ha)).seq (k.rCut hw hb ha))
    (add_comm ..) (k.h.cut_rad w hs hb ha)

lemma ins_rad (hw : High w c) (hs : 0 ≤ s) (hb : 0 < b) (ha : b < a) :
    k.ins c w b a ≫ₐ k.rad c w s a = k.rad c w s b ≫ₐ k.ins c w b a :=
  ((k.rIns hw hb ha).seq (k.rRad hw hs (hb.trans ha))).compare
    ((k.rRad hw hs hb).seq (k.rIns hw hb ha)) (add_comm ..) (k.h.ins_rad w hs hb ha)

lemma rad_cross (hw : High w c) (hv : High w' c) (hq : c ≤ q)
    (e : w.Close w' q) (hs : 0 ≤ s) (hb : 0 < b) (ha : b ≤ a) :
    Δ (k.cut c w' a b ≫ₐ k.rad c w' s b - k.rad c w s a ≫ₐ k.cut c w' a b)
      ((q-c)*(a-b) + -(c*s)) := by
  have ha0 := hb.trans_le ha
  have p := (k.rCut hv hb ha).seq (k.rRad hv hs hb)
  have r := (k.rRad hw hs ha0).seq (k.rCut hv hb ha)
  rw [zero_add] at p
  rw [add_zero] at r
  exact (k.flag hv ha0).cross_error (k.flag hv hb) hq ha
    (S.rad w' s) (S.rad w s a) (fun _ hl h => k.h.cut_rad w' hs hl h)
    (fun _ hl h => k.h.rad_cross e hs hl h)
    (p.sub r)

private lemma radial_pair (hs : 0 < s) (ha : s < a) :
    (basis k.h .origin).Pair s (S.rad .origin s a) (S.cut .origin a (a-s)) where
  pos := hs
  eqn := by linarith
  land := by
    dsimp only [basis]
    rw [← k.h.cut_rad .origin hs.le hs ha.le, k.h.rad_stop hs le_rfl, Mor.seq_zero]
  prefix_iff := by
    intro l t hl hbl e _ x d
    have es : s < t := by linarith
    have ht := hs.trans es
    have hta : t ≤ a := by linarith
    dsimp only [basis]
    rw [k.h.cut_cut .origin hl hbl (by linarith), ← k.h.cut_rad .origin hs.le ht hta,
      ← Mor.seq_assoc, delay_seq, k.h.rad_ker hs es, ← delay_seq,
      show t-s = l by linarith, Mor.seq_assoc,
      k.h.cut_cut .origin hl (by linarith : l ≤ t) hta]

lemma rad_range (hc : 0 < c) (hs : 0 < s) (ha : s < a) (d : ℝ) :
    (K (k.rad c .origin s a) d).range = (K (k.cut c .origin a s) d).ker := by
  have hw := High.origin (D := D) (I := I) hc
  have ha0 := hs.trans ha
  have ht := sub_pos.mpr ha
  have hta : a-s ≤ a := by linarith
  have p := k.radial_pair hs ha
  have u := k.rRad hw hs.le ha0
  refine exact_relay
    (p.ker (k.flag hw ha0) (k.flag hw ht) u (k.rCut hw ht hta) d)
    (k.cut_epic hw ht hta d) (k.cut_epic hw hs ha.le d) ?_ ?_
  · exact (u.seq (k.rCut hw hs ha.le)).compare raised_nil rfl p.land
  · rw [k.rank ht, k.rank ha0, k.rank hs]

lemma rad_reach {z : D.Pt} (hc : 0 < c) (hz : D.val z = c) (hs : 0 ≤ s) (ha : 0 < a) :
    (E).W.Reaches (k.rad c (.fixed z) s a) (2*c*a) := by
  have r := k.h.rad_reach z hs ha
  rw [hz, mul_add] at r
  have u := (k.rRad (.fixed hc hz.ge) hs ha).reaches
    (mul_nonneg hc.le ha.le) (mul_nonneg hc.le hs) r
  rwa [k.fee hc ha, ← two_mul, ← mul_assoc] at u

end Kit
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
