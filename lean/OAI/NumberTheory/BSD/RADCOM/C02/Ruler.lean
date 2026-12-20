module

public import OAI.NumberTheory.BSD.RADCOM.C02.MoneyLse
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft

/-!
# Rulers

Convert money to extended nonnegative quantities at a fixed temperature.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Money
open Filter Topology
open scoped ENNReal

variable {I : Type*} {U : Ultrafilter I} {J r : ℝ}
variable {x y : WithBot (Money U)}

open Real (exp)

/-- A ruler on charges: scale at a positive real separation `J`. -/
public def ruler (J : ℝ) (x : WithBot (Money U)) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ (_ : ↑(cast U r) ≤ x), ENNReal.ofReal (exp (r/J))

public theorem ruler_mono (J : ℝ) : Monotone (ruler (U := U) J) :=
  fun _ _ h => iSup_mono fun _ => iSup_mono' fun k => ⟨k.trans h, le_rfl⟩

public theorem ruler_bot (J : ℝ) : ruler J (⊥ : WithBot (Money U)) = 0 := by
  simp [ruler]

public theorem ruler_cast (hJ : 0 < J) (r : ℝ) :
    ruler (U := U) J (↑(cast U r)) = ENNReal.ofReal (exp (r/J)) := by
  apply le_antisymm
  · refine iSup_le fun _ => iSup_le fun h => ?_
    exact ENNReal.ofReal_le_ofReal <| Real.exp_le_exp.mpr <|
      div_le_div_of_nonneg_right (cast_le.mp (WithBot.coe_le_coe.mp h)) hJ.le
  · exact le_iSup₂_of_le r le_rfl le_rfl

public theorem ruler_zero (hJ : 0 < J) : ruler J (0 : WithBot (Money U)) = 1 := by
  simpa using ruler_cast (U := U) hJ 0

private theorem strict (hJ : 0 < J) : StrictMono (fun a => ENNReal.ofReal (exp (a/J))) :=
  fun _ _ h => (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.exp_pos _).le).mpr
    (Real.exp_lt_exp.mpr ((div_lt_div_iff_of_pos_right hJ).mpr h))

public theorem ruler_le (hJ : 0 < J) :
    ruler J x ≤ ENNReal.ofReal (exp (r/J)) ↔ x ≤ ↑(cast U r) := by
  rw [← ruler_cast (U := U) hJ]
  refine ⟨fun h => ?_, fun h => ruler_mono _ h⟩
  cases x with
  | bot => exact bot_le
  | coe x =>
    by_contra! k
    obtain ⟨e, he, hk⟩ := exists_cast_pos_lt (sub_pos.mpr (WithBot.coe_lt_coe.mp k))
    have h' : ↑(cast U (r + e)) ≤ (x : WithBot (Money U)) := by
      rw [WithBot.coe_le_coe, map_add]
      exact (lt_sub_iff_add_lt'.mp hk).le
    have w := (ruler_mono J h').trans h
    rw [ruler_cast hJ, ruler_cast hJ] at w
    exact (strict hJ (lt_add_of_pos_right r he)).not_ge w

public theorem le_ruler (hJ : 0 < J) :
    ENNReal.ofReal (exp (r/J)) ≤ ruler J x ↔ ↑(cast U r) ≤ x := by
  refine ⟨fun h => ?_, fun h => (ruler_cast hJ _).ge.trans (ruler_mono J h)⟩
  cases x with
  | bot => rw [ruler_bot] at h; exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _) |>.not_ge h).elim
  | coe x =>
    by_contra! k
    obtain ⟨e, he, hk⟩ := exists_cast_pos_lt (sub_pos.mpr (WithBot.coe_lt_coe.mp k))
    have h' : (x : WithBot (Money U)) ≤ ↑(cast U (r - e)) := by
      rw [WithBot.coe_le_coe, map_sub, le_sub_iff_add_le]
      exact (lt_sub_iff_add_lt'.mp hk).le
    exact (strict hJ (sub_lt_self r he)).not_ge (h.trans ((ruler_le hJ).mpr h'))

public theorem ruler_eq (hJ : 0 < J) :
    ruler J x = ENNReal.ofReal (exp (r/J)) ↔ x = ↑(cast U r) := by
  rw [le_antisymm_iff, ruler_le hJ, le_ruler hJ, ← le_antisymm_iff]

private theorem express (hJ : 0 < J) {a : ℝ≥0∞} (ha : a ≠ 0) (hb : a ≠ ∞) :
    ∃ r, a = ENNReal.ofReal (exp (r/J)) := by
  refine ⟨Real.log a.toReal * J, ?_⟩
  rw [mul_div_cancel_right₀ _ hJ.ne', Real.exp_log (ENNReal.toReal_pos ha hb), ENNReal.ofReal_toReal hb]

public theorem exists_cast_of_ruler (hJ : 0 < J) (ha : ruler J x ≠ 0) (hb : ruler J x ≠ ∞) :
    ∃ r, x = ↑(cast U r) := by
  obtain ⟨_, he⟩ := express hJ ha hb
  exact ⟨_, (ruler_eq hJ).mp he⟩

public theorem ruler_mk (hJ : 0 < J) (U : Ultrafilter I) (f : I → ℝ) :
    Tendsto (fun i => ENNReal.ofReal (exp (f i / J))) U (𝓝 (ruler (U := U) J ↑(mk U f))) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨b, hab, hb⟩ := exists_between ha
    obtain ⟨r, rfl⟩ := express hJ (pos_of_gt hab).ne' (ne_top_of_lt hb)
    rw [← not_le, ruler_le hJ, WithBot.coe_le_coe, not_le, ← mk_const] at hb
    exact (eventually_mk_lt hb).mono fun _ hi => hab.trans (strict hJ hi)
  · intro a ha
    obtain ⟨b, hb, hba⟩ := exists_between ha
    obtain ⟨r, rfl⟩ := express hJ (pos_of_gt hb).ne' (ne_top_of_lt hba)
    rw [← not_le, le_ruler hJ, WithBot.coe_le_coe, not_le, ← mk_const] at hb
    exact (eventually_mk_lt hb).mono fun _ hi => (strict hJ hi).trans hba

public theorem ruler_bill (hJ : 0 < J) (U : Ultrafilter I) (p : I → WithBot ℝ) :
    Tendsto (fun i => ENNReal.ofReal (OAI.NumberTheory.ExtendedRiemannHypothesis.expBot (OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot J⁻¹ (p i)))) U
      (𝓝 (ruler J (bill U p))) := by
  rcases cases_bill U p with ⟨h,e⟩|⟨f,h,e⟩
  · rw [e, ruler_bot]
    exact tendsto_const_nhds.congr' (h.mono fun _ hi => by simp [hi])
  rw [e]
  exact (ruler_mk hJ U f).congr' (h.mono fun _ hi => by
    simp only [hi, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_coe, div_eq_inv_mul])

public theorem ruler_add (hJ : 0 < J) (hx : ruler J x ≠ 0 ∨ ruler J y ≠ ∞)
    (hy : ruler J y ≠ 0 ∨ ruler J x ≠ ∞) :
    ruler J (x + y) = ruler J x * ruler J y := by
  obtain ⟨p,rfl⟩ := bill_surj U x
  obtain ⟨q,rfl⟩ := bill_surj U y
  rw [← bill_add]
  refine tendsto_nhds_unique (ruler_bill hJ U _) ?_
  simp only [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add, OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_add, ENNReal.ofReal_mul (OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_nonneg _)]
  exact ENNReal.Tendsto.mul (ruler_bill hJ U p) hx (ruler_bill hJ U q) hy

public theorem ruler_add_cast (hJ : 0 < J) (x : WithBot (Money U)) (r : ℝ) :
    ruler (U := U) J (x + ↑(cast U r)) = ruler J x * ENNReal.ofReal (exp (r/J)) := by
  rw [ruler_add hJ, ruler_cast hJ]
  · right
    rw [ruler_cast hJ]
    exact ENNReal.ofReal_ne_top
  · left
    rw [ruler_cast hJ]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

public theorem ruler_pow (hJ : 0 < J) (x : WithBot (Money U)) :
    ruler J x ^ J = ruler 1 x := by
  cases x with
  | bot => rw [ruler_bot, ruler_bot, ENNReal.zero_rpow_of_pos hJ]
  | coe x =>
    obtain ⟨f,rfl⟩ := mk_surj U x
    refine tendsto_nhds_unique ((ruler_mk hJ U f).ennrpow_const J) ?_
    exact (ruler_mk one_pos U f).congr fun _ => by
      rw [div_one, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
        div_mul_cancel₀ _ hJ.ne']

public theorem ruler_lse {A : Type*} [Fintype A] (hJ : 0 < J) (p : A → WithBot (Money U)) :
    ruler J (lse J p) = ∑ a, ruler J (p a) := by
  obtain ⟨q,rfl⟩ := joint_bill p
  rw [lse_bill hJ.le]
  refine tendsto_nhds_unique (ruler_bill hJ U _) ?_
  simp only [OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_soft hJ.ne', ENNReal.ofReal_sum_of_nonneg (fun _ _ => OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_nonneg _)]
  exact tendsto_finsetSum _ fun _ _ => ruler_bill hJ U _

end OAI.NumberTheory.BSD.RADCOM.Money
