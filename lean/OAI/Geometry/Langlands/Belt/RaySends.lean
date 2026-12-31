module

public import OAI.Geometry.Langlands.Belt.Separate
public import OAI.NumberTheory.Langlands.Velocity
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Integrality along rays implies preservation of velocity flags
-/

@[expose] public noncomputable section

namespace OAI.Geometry.Langlands.Belt

open CategoryTheory.Langlands NumberTheory.Langlands

open scoped Ac
open EBT Finish

universe u
variable [GenericKit.{u}] [VelocityKit.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q : FG C}


variable [RealizationKit.{u}] [LocalCore C] [SemTensor C] [TailTensor C]

open CForm

variable {x : CForm P} {y : CForm Q}
variable {F : Score2 (Sb P)} {G : Score2 (Sb Q)} {f : Mor P Q}

/-- An arrow integral all along a pair of rays respects inclusive cuts. -/
theorem ray_sends
    (h : ∀ t : ℝ, 0 < t → Integral (advance x (F.scale t)) (advance y (G.scale t)) f)
    (a : ℝ) :
    f.push (F.ge a) ≤ G.ge a := by
  rw [Score.ge_eq_iInf_gt G.toScore]
  refine le_iInf₂ fun b hb ↦ ?_
  suffices ((F.ge a).incl ≫ₐ f) ≫ₐ (G.gt b).proj = 0 by
    rwa [← Mor.range_le_ker_iff, Sb.ker_proj, Mor.range_seq, Sb.range_incl] at this
  refine shrink_zero (restrict (F.ge a).incl_monic x) (project (G.gt b).proj_epic y) _
    (fun d hd ↦ ?_)
  let t := (d+1)/(a-b)
  have ht : 0 < t := div_pos (by linarith) (by linarith)
  have hd' : d+b*t ≤ a*t := by
    have : t*(a-b) = d+1 := div_mul_cancel₀ _ (by linarith)
    linarith
  have k := (integral_to_advance _).mp ((integral_from_advance _).mp (h t ht) (a*t)) (b*t)
  rw [Score2.toScore_scale, Score.ge_scale _ ht, mul_div_cancel_right₀ _ ht.ne',
    Score2.toScore_scale, Score.gt_scale _ ht, mul_div_cancel_right₀ _ ht.ne',
    restrict_eshift, project_eshift] at k
  rw [← integral_eshift (b*t), eshift_add]
  exact k.mono (eshift_mono le_rfl hd') le_rfl

theorem ray_sends_gt
    (h : ∀ t : ℝ, 0 < t → Integral (advance x (F.scale t)) (advance y (G.scale t)) f)
    (a : ℝ) :
    f.push (F.gt a) ≤ G.gt a := by
  rw [Mor.push_le_iff]
  refine iSup₂_le fun b hb ↦ Mor.push_le_iff.mp ?_
  exact (ray_sends h b).trans (Score.ge_le_gt _ hb)

end OAI.Geometry.Langlands.Belt
