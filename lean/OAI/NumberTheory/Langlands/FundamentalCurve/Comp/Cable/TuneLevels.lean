module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Tune
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Resonance

/-! Tape and slot levels resulting from a tune. -/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)


open Audit
variable [Venue B] {t} {F : t.Tune} {z : ℝ}

variable {a d w : ℝ}

abbrev tapeNote (F : t.Tune) (d a) := tailcode (play F) a d
abbrev slotNote (F : t.Tune) := resonance (play F)

lemma test_clear (F : t.Tune) (hw : 0 ≤ w) (a) : (t.T w).Clear (test (play F) a w) :=
  clear_iInf (t.neutral hw) fun _ => clear_iInf (t.neutral hw) fun _ =>
    clear_iInf (t.neutral hw) fun i =>
      pull_clear (t.neutral hw) (t.neutral i.1) (clear_play F i.1) (t.clip ..)

lemma tape_full (F : t.Tune) (d) (n : a ≤ 0) : tapeNote F d a = ⊤ := by
  have h := test_anti (play F) (w:=a+d) n
  rw [test_zero] at h
  rw [tapeNote,tailcode,top_unique h,Mor.pull_top]

lemma slot_full (F : t.Tune) (I) (n : a ≤ 0) : slotNote F I a = ⊤ := by
  apply top_unique
  apply le_trans _ (resonance_anti (play F) I n)
  apply le_iInf₂
  intro w _
  rw [test_zero,Mor.pull_top]

lemma tape_anti (F : t.Tune) (hd : 0 ≤ d) : Antitone (tapeNote F d) := by
  intro a b h
  rcases le_total 0 a with p|p
  · exact tail_anti _ hd p h
  · rw [tape_full F _ p]; exact le_top


lemma tape_clear (F : t.Tune) (hd : 0 ≤ d) (a) : (t.T d).Clear (tapeNote F d a) := by
  rcases le_total 0 a with p|p
  · have h := add_nonneg p hd
    exact pull_clear (t.neutral hd) (t.neutral h) (test_clear F h a) (t.back ..)
  · rw [tape_full F _ p]
    exact (t.neutral hd).isRankSub_clear.top_mem

lemma slot_anti (F : t.Tune) (I) : Antitone (slotNote F I) :=
  resonance_anti ..

namespace Melodic
variable (f : Melodic F z)
include f

lemma rate_short (h : z < a) : rate (play F) a = 0 := by
  have b := (f.law.area f.pos h.le).1
  dsimp only at b
  rw [f.exact_size h.le,f.exact_size le_rfl,sub_self] at b
  exact le_antisymm (not_lt.mp (fun p => b.not_gt (mul_pos (sub_pos.mpr h) p))) (rk_nonneg _)

lemma tape_size (hd : 0 ≤ d) (a) : rk (tapeNote F d a) = d*rate (play F) a := by
  rcases le_total 0 a with p|p
  · exact f.law.size p hd
  · rw [rate,←tapeNote,tape_full F 1 p,tape_full F d p,t.full hd,t.full zero_le_one]
    ring

lemma slot_size (I a) : rk (slotNote F I a) = t.mass I * rate (play F) a := by
  rcases le_total 0 a with p|p
  · exact f.saturated.resonance_size I p
  · rw [rate,←tapeNote,tape_full F 1 p,slot_full F _ p,t.top_slot _ le_rfl,t.full zero_le_one]
    ring


lemma tape_short (hd : 0 ≤ d) (h : z < a) : tapeNote F d a = ⊥ :=
  (eq_of_le_of_rk_ge bot_le (by rw [f.tape_size hd,f.rate_short h,mul_zero,rk_bot])).symm
lemma slot_short (I) (h : z < a) : slotNote F I a = ⊥ :=
  (eq_of_le_of_rk_ge bot_le (by rw [f.slot_size,f.rate_short h,mul_zero,rk_bot])).symm

lemma saved (I) (w) :
    (t.signal I w).pull (play F w) ≤ slotNote F I (w-t.mass I) := by
  rcases le_total 0 (w-t.mass I) with p|p
  · exact f.saturated.survivor I p (sub_add_cancel ..).le
  · rw [slot_full F _ p]; exact le_top

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Melodic
