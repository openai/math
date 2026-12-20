module

import OAI.NumberTheory.BSD.Prob.Degree.Call
import OAI.NumberTheory.BSD.C05.Flags.Grading
public import OAI.NumberTheory.BSD.C05.Energy.Grad.Degree
public import OAI.NumberTheory.BSD.Prob.Degree.LawDefs
public import OAI.NumberTheory.BSD.Prob.Degree.Splits

/-! Grading at split endpoints preserves calls. -/

public section
open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Degree

variable {L : Type*} [RankLat L] {D : Degree L}

lemma Splits.callBetween_of_yes_le {p : Cell L} (hp : D.Splits p)
    {b : L} (hb : p.yes ≤ b) (s : ℝ) :
    D.callBetween p.yes b s = D.callOn b s - D.callOn p.yes s := by
  have hpb := Cell.preserves_of_yes_le hb
  rw [hp.callBetween_eq hp.yes hb (Cell.preserves_of_yes_le le_rfl) hpb,
    hp.callOn_eq hpb, inf_eq_right.mpr hb, inf_idem, p.inf_eq_bot,
    callBetween_self D hp.yes, callBetween_bot]
  abel

lemma gradingRegular_of_splits {g : Grading L}
    (hs : ∀ i, ∃ p, D.Splits p ∧ p.yes = g.hi i) : D.GradingRegular g := by
  have hr : ∀ a, g.Vertex a → D.reg a := by
    rintro _ (rfl|⟨i,rfl⟩)
    · exact D.reg_bot
    obtain ⟨p, hp, he⟩ := hs i
    rw [← he]; exact hp.yes
  exact fun i => ⟨hr _ (g.vertex_lo i), hr _ (g.vertex_hi i)⟩

/-- Telescoping the call function across individually splitting prefixes. -/
lemma call_eq_sum_between (g : Grading L)
    (hs : ∀ i, ∃ p, D.Splits p ∧ p.yes = g.hi i) (s : ℝ) :
    D.call s = ∑ i, D.callBetween (g.lo i) (g.hi i) s := by
  have eq := g.tele (fun a => D.callOn a s)
  simp only [callOn_top, callOn_bot, sub_zero] at eq
  rw [← eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases g.vertex_lo i with h|⟨j,h⟩
  · simp [h]
  obtain ⟨p, hp, he⟩ := hs j
  have hlo : p.yes = g.lo i := he.trans h.symm
  rw [← hlo, hp.callBetween_of_yes_le (hlo.trans_le (g.le i))]

lemma call_graded_of_splits {g : Grading L} (hg : D.GradingRegular g)
    (hs : ∀ i, ∃ p, D.Splits p ∧ p.yes = g.hi i) :
    (D.graded hg).call = D.call := by
  funext s
  rw [graded, call_pi, D.call_eq_sum_between g hs]
  exact Finset.sum_congr rfl fun i _ => congrFun (D.call_interval (hg i).1 (hg i).2) s

lemma law_graded_of_splits {g : Grading L} (hg : D.GradingRegular g)
    (hs : ∀ i, ∃ p, D.Splits p ∧ p.yes = g.hi i) :
    (D.graded hg).law = D.law :=
  (D.graded hg).law_congr (D.call_graded_of_splits hg hs)

end OAI.NumberTheory.BSD.Degree
