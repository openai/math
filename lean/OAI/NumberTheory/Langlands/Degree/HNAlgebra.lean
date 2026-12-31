module

public import OAI.NumberTheory.Langlands.Degree.HN
public import OAI.NumberTheory.Langlands.DegreeAlgebra
public import OAI.NumberTheory.Langlands.Degree.LovaszDefs
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Slope bounds and affine changes of unit
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Degree

open scoped NNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable (D : Degree L)

theorem hn_le_constant_iff_isOpt_bot (a : ℝ) :
    D.hn ≤ .constant a ↔ D.IsOpt a ⊥ := by
  rw [← Score.gt_eq_bot]
  exact ⟨fun h => h ▸ D.opt_hn_gt a, fun h => bot_unique h.hn_gt_le⟩

theorem constant_le_hn_iff_isOpt_top (a : ℝ) :
    .constant a ≤ D.hn ↔ D.IsOpt a ⊤ := by
  rw [← Score.ge_eq_top]
  exact ⟨fun h => h ▸ D.opt_hn_ge a, fun h => top_unique h.le_hn_ge⟩

theorem isOpt_iff_forall_le (t : ℝ) (x : L) :
    D.IsOpt t x ↔ ∀ y, D.net t y ≤ D.net t x := by
  refine ⟨fun h y => (D.net_le_profit ..).trans_eq h.symm, fun h => ?_⟩
  exact (D.net_le_profit ..).antisymm (by rw [D.coe_profit]; exact iSup_le h)

theorem hn_le_constant_iff (a : ℝ) :
    D.hn ≤ .constant a ↔ ∀ x, D x ≤ ↑(a * rk x) := by
  rw [hn_le_constant_iff_isOpt_bot, isOpt_iff_forall_le, net_bot]
  simp [net, EReal.sub_le_iff_le_add]

theorem constant_le_hn_iff (a : ℝ) :
    .constant a ≤ D.hn ↔ ∀ x, D x ≤ ↑(D.total - a * (rk (⊤ : L) - rk x)) := by
  rw [constant_le_hn_iff_isOpt_top, isOpt_iff_forall_le]
  congr! 1 with x
  rw [net, net, ← coe_total,
    EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    ← EReal.coe_sub, ← EReal.coe_add]
  ring_nf

theorem hn_eq_zero_iff :
    D.hn = 0 ↔ D.Neutral := by
  rw [Score.zero_def, le_antisymm_iff, hn_le_constant_iff, constant_le_hn_iff]
  simp only [zero_mul, sub_zero, EReal.coe_zero, coe_total]
  exact and_congr_right fun h => ⟨fun h' => (h ⊤).antisymm (by simpa using h' ⊥),
    fun h' => by rwa [h']⟩

theorem Neutral.hn_eq_zero {D : Degree L} (h : D.Neutral) : D.hn = 0 :=
  D.hn_eq_zero_iff.mpr h

@[simp]
theorem hn_zero : (0 : Degree L).hn = 0 :=
  Neutral.hn_eq_zero ⟨fun _ => le_rfl, rfl⟩

@[simp] theorem net_add_flat (a t : ℝ) (x : L) :
    (D + flat a).net t x = D.net (t - a) x := by
  rw [net, add_apply, flat_apply, net, sub_eq_add_neg,
    add_assoc, ← EReal.coe_neg, ← EReal.coe_add]
  simp only [sub_eq_add_neg, ← EReal.coe_neg]
  ring_nf

@[simp] theorem profit_add_flat (a t : ℝ) :
    (D + flat a).profit t = D.profit (t - a) := by
  apply EReal.coe_eq_coe_iff.mp
  simp only [coe_profit, net_add_flat]

@[simp] theorem hn_add_flat (a : ℝ) :
    (D + flat a).hn = D.hn.addConst a := by
  symm
  refine IsHN.eq fun t => ?_
  rw [net_add_flat, Score.ge_addConst, profit_add_flat, net_hn_ge]

@[simp] theorem hn_flat (a : ℝ) :
    (flat a : Degree L).hn = .constant a := by
  rw [← zero_add (flat a), hn_add_flat, hn_zero]
  ext t
  simp [Score.zero_def]

omit [CutOK L] in
theorem net_smul_mul (r : ℝ≥0) (t : ℝ) (x : L) :
    (r • D).net (r * t) x = ↑(r : ℝ) * D.net t x := by
  have hr : 0 ≤ (↑(r : ℝ) : EReal) := EReal.coe_nonneg.mpr r.2
  rw [net, smul_apply, net, EReal.mul_sub_of_nonneg_of_ne_top hr (EReal.coe_ne_top _),
    ← EReal.coe_mul, mul_assoc]

theorem profit_smul_mul (r : ℝ≥0) (t : ℝ) :
    (r • D).profit (r * t) = r * D.profit t := by
  apply EReal.coe_eq_coe_iff.mp
  rw [EReal.coe_mul, coe_profit]
  apply le_antisymm
  · refine iSup_le fun x => ?_
    rw [net_smul_mul]
    exact mul_le_mul_of_nonneg_left (D.net_le_profit ..) (EReal.coe_nonneg.mpr r.2)
  · exact le_iSup_of_le (D.hn.ge t) (by rw [net_smul_mul, net_hn_ge])

@[simp] theorem hn_smul (r : ℝ≥0) :
    (r • D).hn = D.hn.scale r := by
  rcases r.2.eq_or_lt with h|h
  · have : r = 0 := Subtype.ext h.symm
    subst r
    simp [Score.scale_neg_or_zero _ (le_refl 0)]
  symm
  refine IsHN.eq fun t => ?_
  obtain ⟨s,rfl⟩ : ∃ s, t = r * s := ⟨t/r, (mul_div_cancel₀ _ h.ne').symm⟩
  have hr : 0 < (r : ℝ) := h
  rw [Score.ge_scale _ hr, mul_div_cancel_left₀ _ hr.ne',
    net_smul_mul, profit_smul_mul, net_hn_ge, EReal.coe_mul]

end OAI.NumberTheory.Langlands.Degree
