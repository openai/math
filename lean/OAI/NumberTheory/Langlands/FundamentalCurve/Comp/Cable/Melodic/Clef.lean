module

public import OAI.NumberTheory.Langlands.Score.ScaleBar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.TuneLevels

/-! Comparison scores in slot and tape. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)


open Audit
variable [Venue B] {t} {F : t.Tune} {z : ℝ}
namespace Melodic
variable {d : ℝ}

def tapeScore (h : Melodic F z) (p : 0 ≤ d) : Score (t.T d).Cut where
  ge := tapeNote F d
  ge_eq a := by
    refine le_antisymm (le_iInf₂ fun _ l => tape_anti F p l.le) ?_
    rcases le_total a 0 with k|k
    · rw [tape_full F _ k]; exact le_top
    · exact h.law.limit_tail p k (fun b _ l => iInf₂_le b l)
  iSup_ge_eq_top := top_unique ((tape_full F d le_rfl).ge.trans (le_iSup _ _))
  iInf_ge_eq_bot := bot_unique (iInf_le_of_le _ (h.tape_short p (lt_add_one z)).le)

def slotScore (h : Melodic F z) (I) : Score (t.S I 0).Cut where
  ge := slotNote F I
  ge_eq _ := le_antisymm (le_iInf₂ fun _ l => slot_anti F I l.le)
    (h.law.limit_resonance I (fun b _ l => iInf₂_le b l))
  iSup_ge_eq_top := top_unique ((slot_full F I le_rfl).ge.trans (le_iSup _ _))
  iInf_ge_eq_bot := bot_unique (iInf_le_of_le _ (h.slot_short I (lt_add_one z)).le)

variable (h : Melodic F z)

lemma tapeScope (p : 0 ≤ d) : (h.tapeScore p).InRange 0 z :=
  Score.confined (fun _ => tape_full F d) (fun _ => h.tape_short p)
lemma slotScope (I) : (h.slotScore I).InRange 0 z :=
  Score.confined (fun _ => slot_full F I) (fun _ => h.slot_short I)

lemma tapeMean (p : 0 ≤ d) :
    (h.tapeScore p).mean = d * ∫ a in 0..z, level F a := by
  rw [(h.tapeScope p).area h.pos]
  simp only [tapeScore,h.tape_size p,intervalIntegral.integral_const_mul]
  rw [←h.exact_size le_rfl,h.law.integral h.pos]

lemma slotMean (I) :
    (h.slotScore I).mean = t.mass I * ∫ a in 0..z, level F a := by
  rw [(h.slotScope I).area h.pos]
  simp only [slotScore,h.slot_size,intervalIntegral.integral_const_mul]
  rw [←h.exact_size le_rfl,h.law.integral h.pos]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Melodic
