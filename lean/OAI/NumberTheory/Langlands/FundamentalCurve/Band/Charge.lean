module

public import OAI.NumberTheory.Langlands.Primitive

/-! Cost formulas. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Band

open _root_.MeasureTheory Filter Set Topology TimeGroup

lemma slope_integrable (P Q : Scalar) (x) :
    Integrable (fun a => min (τ P (a+x)) (τ Q a)) := by
  have := (τ_int (P.right (atTime x)⁻¹)).inf (τ_int Q)
  change Integrable (fun a => min (τ _ a) (τ Q a)) at this
  simpa only [atTime_inv, τ_right, sub_neg_eq_add] using this

lemma long_integrable (P Q : Scalar) (x) :
    Integrable (fun a => Real.exp a * τ Q a * τ P (a+x)) := by
  have hw : Integrable (fun a => Real.exp a * τ Q a) := by
    have e : τ (Q.weight 1) = fun a => Real.exp a * τ Q a := by
      ext a
      rw [τ, Profile.weight_apply, one_mul]
      rfl
    rw [← e]
    exact τ_int _
  obtain ⟨C, hC⟩ := P.bdd
  exact hw.mul_bdd ((τ_meas P).comp (measurable_id.add_const x)).aestronglyMeasurable
    (Eventually.of_forall (fun a => hC _))

namespace Tariff

variable {L : Scalar → Scalar → ℝ → ℝ} (h : Tariff L) (P Q : Scalar) (x : ℝ)
include h

lemma fee_meas (d) : Measurable (fee (price L) P Q x d) := by
  have hk := h.price_cont.measurable.comp
    (((τ_meas P).comp (measurable_id.add_const x)).prodMk
      ((τ_meas Q).prodMk
        (show Measurable (fun a => d * Real.exp (-a)) by fun_prop)))
  exact Real.measurable_exp.mul hk

lemma fee_bound {d} (hd : 0 ≤ d) (a) :
    ‖fee (price L) P Q x d a‖ ≤ d * τ Q a := by
  obtain ⟨h0, h1⟩ := h.price_interval' (τ_nn P (a+x)) (τ_nn Q a)
    (mul_nonneg hd (Real.exp_pos (-a)).le)
  rw [fee, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le h0)]
  apply (mul_le_mul_of_nonneg_left h1 (Real.exp_pos a).le).trans
  rw [Real.exp_neg, ← mul_assoc, mul_comm d, ← mul_assoc,
    mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) hd

lemma fee_int {d} (hd : 0 ≤ d) : Integrable (fee (price L) P Q x d) :=
  ((τ_int Q).const_mul d).mono' (h.fee_meas _ _ _ _).aestronglyMeasurable
    (Eventually.of_forall (h.fee_bound _ _ _ hd))

lemma fee_slope :
    Tendsto (fun d => (∫ a, fee (price L) P Q x d a) / d) (𝓝[>] 0)
      (𝓝 (∫ a, min (τ P (a+x)) (τ Q a))) := by
  simp_rw [← integral_div]
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall
    (fun d => ((h.fee_meas _ _ _ d).div_const d).aestronglyMeasurable))
    ?_ (τ_int Q) (Eventually.of_forall (fun a => ?_))
  · filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
    filter_upwards with a
    rw [norm_div, Real.norm_of_nonneg hd.le, div_le_iff₀ hd, mul_comm]
    exact h.fee_bound _ _ _ hd.le _
  · have hm : Tendsto (fun d => d * Real.exp (-a)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hm : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using hm.mul_const (Real.exp (-a))
      · filter_upwards [self_mem_nhdsWithin] with d hd
        exact mul_pos hd (Real.exp_pos _)
    refine ((h.price_slope (τ_nn P (a+x)) (τ_nn Q a)).comp hm).congr (fun d => ?_)
    rw [Function.comp_apply, fee, Real.exp_neg]
    rw [div_eq_mul_inv, mul_inv, inv_inv]
    ring

lemma fee_long {d} (cut : Cutoff P Q d) :
    ∫ a, fee (price L) P Q x d a = ∫ a, Real.exp a * τ Q a * τ P (a+x) := by
  obtain ⟨hd, s, t, hc⟩ := cut
  apply integral_congr_ae
  filter_upwards [hc, (measurePreserving_add_right volume x).quasiMeasurePreserving.ae hc]
    with a ha hb
  rw [fee]
  rcases (τ_nn Q a).eq_or_lt with he|he
  · rw [(h.price_ramp (τ_nn P _) (τ_nn Q a)).zero
          (by rw [← he, mul_zero]) _ (mul_nonneg hd (Real.exp_pos _).le), ← he]
    ring
  · have h1 : τ P (a+x) + τ Q a ≤ d * Real.exp (-a) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact (mul_le_mul_of_nonneg_left (add_le_add hb.1 ha.2.1) (Real.exp_pos _).le).trans
        (ha.2.2 he)
    rw [h.price_long (τ_nn P _) (τ_nn Q _) h1]
    ring

lemma fee_shift {d} (hd : 0 ≤ d) :
    L (P.right (atTime (-x))) Q d = ∫ a, fee (price L) P Q x d a := by
  rw [h.integral_price _ _ hd]
  simp_rw [fee, τ_right, add_zero, sub_neg_eq_add]

lemma formula {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas} [A.Valid]
    {J : Type} [Finite J] {y i : J} {w : NNReal} {z : T.Z}
    (e : ∀ d, 0 ≤ d →
      length A y i w P Q z d = L (P.right (atTime (-z.1.toAdd))) Q d) :
    Formula A y i (price L) w P Q z where
  integrable := h.fee_int _ _ _
  eq_integral hd := (e _ hd).trans (h.fee_shift _ _ _ hd)
  slope := by
    refine (h.fee_slope P Q z.1.toAdd).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
    rw [e d hd.le, h.fee_shift _ _ _ hd.le]
  long cut := by rw [e _ cut.1, h.fee_shift _ _ _ cut.1, h.fee_long _ _ _ cut]

end Tariff
end OAI.NumberTheory.Langlands.FundamentalCurve.Band
