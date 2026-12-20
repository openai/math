module
public import OAI.NumberTheory.HeckeWeil.EN.ProbeBounds
public import OAI.NumberTheory.HeckeWeil.EN.FunctorOps
public import OAI.NumberTheory.HeckeWeil.EN.ImageAPI
public import OAI.NumberTheory.HeckeWeil.EN.ProvePromotion

/-!
# Assembly of ImageAPI
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

variable {s : Scale} {A B : Reg s}

lemma images (G : Geo s) (f : Value A B) [EA G] : ImageResults G f where
  emit_comp hf := ENProof.emit_comp hf
  emit_pull hf := ENProof.emit_pull hf
  pull_le hf := ENProof.pull_le hf
  pull_le_iff hf := ENProof.pull_le_iff hf
  le_push hf := ENProof.le_push hf
  le_push_iff hf := ENProof.le_push_iff hf
  pull_emit hf := ENProof.pull_emit hf
  emit_push hf := ENProof.emit_push hf
  pull_lower hf := ENProof.pull_lower hf
  push_upper hf := ENProof.push_upper hf
  pull_upper hf := ENProof.pull_upper hf
  push_lower hf := ENProof.push_lower hf
  pull_cap hf := ENProof.pull_cap hf
  push_cap hf := ENProof.push_cap hf
  pull_anchor hf := ENProof.pull_anchor hf
  push_anchor hf := ENProof.push_anchor hf
  pull_raise hf := ENProof.pull_raise hf
  push_lowering hf := ENProof.push_lowering hf
  pull_shift hf := ENProof.pull_shift hf
  push_shift hf := ENProof.push_shift hf
  shift_pull hf := ENProof.shift_pull hf
  shift_push hf := ENProof.shift_push hf
  pull_clip hf := ENProof.pull_clip hf
  pull_mono hf := ENProof.pull_mono hf
  push_mono hf := ENProof.push_mono hf
  pull_sup hf := ENProof.pull_sup hf
  push_inf hf := ENProof.push_inf hf
  pull_comp hf := ENProof.pull_comp hf
  push_comp hf := ENProof.push_comp hf
  pull_pull hf := ENProof.pull_pull hf
  pull_pair hf := ENProof.pull_pair hf
  pull_prod hf := ENProof.pull_prod hf
  push_row hf := ENProof.push_row hf
  push_prod hf := ENProof.push_prod hf
  pull_inf_push hf := ENProof.pull_inf_push hf
  push_sup_pull hf := ENProof.push_sup_pull hf
  pull_push hf := ENProof.pull_push hf
  push_pull hf := ENProof.push_pull hf
  pull_interval hf := ENProof.pull_interval hf
  push_interval hf := ENProof.push_interval hf
  pull_neg hf := ENProof.pull_neg hf
  pull_add hf := ENProof.pull_add hf
  pull_sub hf := ENProof.pull_sub hf
  pull_eq hf := ENProof.pull_eq hf
  pull_tiny hf := ENProof.pull_tiny hf
  push_tiny hf := ENProof.push_tiny hf
  len_pull hf := ENProof.len_pull hf
  gap_pull_push hf := ENProof.gap_pull_push hf
  gap_pull hf := ENProof.gap_pull hf
  gap_push hf := ENProof.gap_push hf
  len_pull_le hf := ENProof.len_pull_le hf
  len_pull_zero hf := ENProof.len_pull_zero hf
  dist_pull hf := ENProof.dist_pull hf
  dist_push hf := ENProof.dist_push hf
  continuous_pull hf := ENProof.continuous_pull hf
  continuous_push hf := ENProof.continuous_push hf
  val_twist hf := ENProof.val_twist hf
  twist_cap hf := ENProof.twist_cap hf
  emit_twist hf := ENProof.emit_twist hf
  ker_twist hf := ENProof.ker_twist hf
  port_twist hf := ENProof.port_twist hf
  val_pull hf := ENProof.val_pull hf
  sup_twist hf := ENProof.sup_twist hf
  gap_twist hf := ENProof.gap_twist hf
  emit_inf hf := ENProof.emit_inf hf
  emit_inf_inf hf := ENProof.emit_inf_inf hf
  emit_sup_sup hf := ENProof.emit_sup_sup hf

lemma miscImages (G : Geo s) [EA G] : ImageMiscResults G where
  emit_tiny hf := ENProof.emit_tiny hf
  pull_eq_anchor := ENProof.pull_eq_anchor
  pull_id := ENProof.pull_id
  push_id := ENProof.push_id
  pull_zero := ENProof.pull_zero
  push_zero := ENProof.push_zero
  pull_act := ENProof.pull_act
  push_apply := ENProof.push_apply
  pull_fst := ENProof.pull_fst
  pull_snd := ENProof.pull_snd
  fresh_balanced := ENProof.fresh_balanced
  fresh_chord := ENProof.fresh_chord

lemma defectResults (G : Geo s) : DefectResults G :=
  ⟨ENProof.defect_le_entropy⟩

/-- ImageAPI, including PromotionAPI. -/
theorem imageAPI : ImageAPI where
  toPromotionAPI := promotionAPI
  image G _ _ f _ _ := images G f
  imageMisc G _ _ := miscImages G
  defect G _ _ := defectResults G

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
