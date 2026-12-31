module

import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Score.Bounds
public import OAI.NumberTheory.Langlands.VelocityChip

/-!
# Clip a velocity point below the chip at a threshold
-/

public section
namespace OAI.NumberTheory.Langlands.CForm

open EBT
open scoped Ac

variable [GenericKit.{0}] [VelocityKit.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C] {P : FG C}

lemma peep_chip (x : CForm P) {h k s : ℝ} (hh : 0 ≤ h) (hs : 0 < s)
    {F : Score2 (Sb P)} {U : Sb P} (le : F.gt k ≤ U) :
    eshift (advance x (F.scale s)) (0-k*s) ⊓ eshift x h ⊔ x ≤ chip x U h := by
  refine sup_le ?_ (le_chip ..)
  rcases hh.eq_or_lt with rfl | hh'
  · rw [eshift_zero]
    exact inf_le_right.trans (le_chip ..)
  rw [← advance_ind x U hh, le_advance]
  intro t
  by_cases ht : h ≤ t
  · exact mono_project _ (inf_le_right.trans (eshift_mono le_rfl ht))
  rw [← advance_addConst, project_eshift]
  refine (mono_project _ inf_le_left).trans (project_advance _ ?_ _)
  rw [Sb.ker_proj, Score2.toScore_addConst, Score2.toScore_scale, Score.gt_addConst,
    Score.gt_scale _ hs, Score2.toScore_scale, Score.gt_scale _ hh',
    Score2.toScore_ind, Score.gt_ind]
  rw [ite_eq_left (show t/h < 1 from (div_lt_one hh').mpr (not_le.mp ht))]
  split
  · exact le_top
  · rename_i hn
    exact (F.toScore.gt_antitone ((le_div_iff₀ hs).mpr (by
      linarith [(le_div_iff₀ hh').mp (not_lt.mp hn)]))).trans le

end OAI.NumberTheory.Langlands.CForm
