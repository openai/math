module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.Analysis.AsymptoticField.ElemReg
public import OAI.Analysis.AsymptoticField.DirectionalJets

/-!
# Jets of Colombeau elementary functions

The exponential, on input with controlled positive part, has all
derivatives bounded by the norm of its value, even when this value is
zero. The logarithm is a regular symbol of order zero: it and its
derivatives scaled at input radius are bounded in norm by one.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open Filter Set
open scoped Topology FastCol

variable [Scale] {a : 𝓡}

lemma cjet_cexp (ha : ExpOK a) : JetBound {v | ‖v‖ ≤ 1} cexp a ‖cexp a‖ := by
  refine ⟨regularAt_cexp ha, fun vs h => ?_⟩
  rw [cds_cexp univ_mem ha, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.prod_cons, norm_mul]
    exact ProductBound.le_one (h v (by simp)) (norm_nonneg _)
      (ih (fun w hw => h w (List.mem_cons_of_mem _ hw)))

lemma cjet_clog (ha : a ≠ 0) : JetBound {v | ‖v‖ ≤ ‖a‖} clog a 1 := by
  refine JetBound.of_dirDerivWithin (regularAt_clog ha) (norm_clog_le _) (fun v hv => ?_)
  have hi : JetBound {v | ‖v‖ ≤ ‖a‖} (fun v => v) a ‖a‖ :=
    JetBound.id le_rfl (fun _ h => h)
  apply (((JetBound.const v).mul (hi.inv ha le_rfl)).mono ?_).congr
  · filter_upwards [compl_singleton_mem_nhds ha] with b hb
    rw [dirDerivWithin, fderivWithin_univ, (hasDerivAt_clog hb).hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  · rw [← div_eq_mul_inv, div_le_one (norm_pos_iff.mpr ha)]
    exact hv

lemma cjet_crpow (ha : a ≠ 0) (r : ℝ) :
    JetBound {v | ‖v‖ ≤ ‖a‖} (fun v => crpow v r) a ‖crpow a r‖ := by
  rw [crpow_def ha]
  apply ((cjet_cexp (expOK_clog_mul a r)).comp_ball (f := fun v => clog v * fixed r)
    (((cjet_clog ha).mul (JetBound.const (fixed r))).mono (by simpa using norm_fixed_le r))).congr
  filter_upwards [compl_singleton_mem_nhds ha] with b hb
  exact crpow_def hb r

lemma cjet_csqrt (ha : 0 < a) :
    JetBound {v | ‖v‖ ≤ ‖a‖} csqrt a ‖csqrt a‖ := by
  rw [← crpow_one_div_two ha.le]
  apply (cjet_crpow ha.ne' _).congr
  filter_upwards [lt_mem_nhds ha] with b hb
  exact (crpow_one_div_two (mem_Ioi.mp hb).le).symm

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {P : Set X} {x : X} {f : X → 𝓡} {A : ℝ}

lemma JetBound.cexp (hf : JetBound P f x A) (hx : ExpOK (f x)) (h : A ≤ 1) :
    JetBound P (fun y => cexp (f y)) x ‖cexp (f x)‖ :=
  (cjet_cexp hx).comp_ball (hf.mono h)

lemma JetBound.clog (hf : JetBound P f x A) (hx : f x ≠ 0) (h : A ≤ ‖f x‖) :
    JetBound P (fun y => clog (f y)) x 1 :=
  (cjet_clog hx).comp_ball (hf.mono h)

lemma JetBound.csqrt (hf : JetBound P f x A) (hx : 0 < f x) (h : A ≤ ‖f x‖) :
    JetBound P (fun y => csqrt (f y)) x ‖csqrt (f x)‖ :=
  (cjet_csqrt hx).comp_ball (hf.mono h)

lemma JetBound.crpow (hf : JetBound P f x A) (hx : f x ≠ 0) (h : A ≤ ‖f x‖) (r : ℝ) :
    JetBound P (fun y => crpow (f y) r) x ‖crpow (f x) r‖ :=
  (cjet_crpow hx r).comp_ball (hf.mono h)

lemma JetBound.cexp' (hf : JetBound P f x A) (hx : ExpOK (f x)) (h : A ≤ max 1 ‖f x‖) :
    JetBound P (fun y => AsymptoticField.cexp (f y)) x ‖AsymptoticField.cexp (f x)‖ := by
  rcases le_or_gt A 1 with h₁ | h₁
  · exact hf.cexp hx h₁
  apply JetBound.comp_ball _ hf
  have hn : 1 < ‖f x‖ := h₁.trans_le ((le_max_iff.mp h).resolve_left h₁.not_ge)
  have hz : f x < 0 := lt_of_not_ge (fun hh => hn.not_ge (hx.norm_le hh))
  refine ⟨regularAt_cexp hx, fun vs _ => ?_⟩
  rw [cds_cexp univ_mem hx, cexp_eq_zero hz hn, mul_zero]

end AsymptoticField

end

end OAI.Analysis
