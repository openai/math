module

public import OAI.NumberTheory.HeckeWeil.AR.Strike

/-!
# Existence of strike law

Construct decreasing quantiles by minimizing the tilts of a convex price curve.
Secant bounds place the tails of their distribution, and identify the
expectations of capped payoffs by subdivision. Pass to uncapped payoffs.

This gives the `PricePair` construction theorem (`law`, `call`, `mean`, etc.).
Next, `Displ` applies this with `C` and `D` the calls in the two orientations in WBT.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

open Strike

/-- Increment formula for the price `C`, via spread payoffs (thus not needing
prior integrability of the coordinate). -/
def Tracks (μ : Measure ℝ) (C : ℝ → ℝ) : Prop :=
  ∀ s t : ℝ, s < t → C s - C t = ∫ x, spread s t x ∂μ

namespace Tracks

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {C D : ℝ → ℝ} {m s t : ℝ}

lemma reverse (h : Tracks μ C)
    (he : ∀ s, C s - D (-s) = m - μ.real univ * s) :
    Tracks (rev μ) D := by
  intro s t hst
  rw [integral_map measurable_neg.aemeasurable (spread_int ..).1]
  have e : (fun x => spread s t (-x)) = fun x => (t - s) - spread (-t) (-s) x := by
    ext x
    unfold spread
    grind
  rw [e, integral_sub (integrable_const _) (spread_int ..), integral_const,
    ← h _ _ (neg_lt_neg hst), smul_eq_mul]
  have hs := he (-s)
  have ht := he (-t)
  rw [neg_neg] at hs ht
  linarith

/-- Recover integrability of the payoff and exact price by monotone convergence. -/
lemma payoff (h : Tracks μ C) (hc : 0 ≤ C) (ht : Tendsto C atTop (𝓝 0)) (s : ℝ) :
    Integrable (fun x => max (x - s) 0) μ ∧ strike μ s = C s := by
  have e : (∫⁻ x, ENNReal.ofReal (max (x - s) 0) ∂μ) = ENNReal.ofReal (C s) := by
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C s - C n))
        atTop (𝓝 (ENNReal.ofReal (C s))) := by
      simpa [Function.comp_def] using
        ENNReal.tendsto_ofReal ((ht.comp tendsto_natCast_atTop_atTop).const_sub (C s))
    refine tendsto_nhds_unique_of_eventuallyEq
      (lintegral_tendsto_of_tendsto_of_monotone
        (f := fun n x => ENNReal.ofReal (spread s n x))
        (fun n => (spread_int ..).aemeasurable.ennreal_ofReal)
        (.of_forall fun x i j hij => ENNReal.ofReal_le_ofReal (sub_le_sub le_rfl
          (max_le_max (sub_le_sub_left (Nat.cast_le.mpr hij) x) le_rfl)))
        (.of_forall fun x => tendsto_const_nhds.congr' ?_)) hlim ?_
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with n hn
      rw [spread, max_eq_right (sub_nonpos.mpr hn), sub_zero]
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop s)] with n hn
      rw [h _ _ hn, ofReal_integral_eq_lintegral_ofReal (spread_int ..)
        (.of_forall (spread_nonneg hn.le))]
  have hp : 0 ≤ᵐ[μ] fun x => max (x - s) 0 := .of_forall fun _ => le_max_right ..
  have hm : AEStronglyMeasurable (fun x => max (x - s) 0) μ := by fun_prop
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hp).mpr (e.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [strike, integral_eq_lintegral_of_nonneg_ae hp hm, e, ENNReal.toReal_ofReal (hc s)]

/-- A telescoping secant test, by iterative error-halving. -/
lemma unique {G V : ℝ → ℝ}
    (h : ∀ s t, s < t → |G s - G t| ≤ (V s - V t) * (t - s))
    (hst : s < t) :
    G s = G t := by
  have k (n : ℕ) (a b : ℝ) (hab : a < b) :
      |G a - G b| ≤ (1 / 2 : ℝ) ^ n * ((V a - V b) * (b - a)) := by
    induction n generalizing a b with
    | zero => simpa using h a b hab
    | succ n ih =>
      calc
        _ ≤ |G a - G ((a + b) / 2)| + |G ((a + b) / 2) - G b| := abs_sub_le ..
        _ ≤ _ := (add_le_add (ih a _ (by linarith)) (ih _ b (by linarith))).trans_eq
          (by rw [pow_succ]; ring)
  have hm := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const _)
    (fun n => k n s t hst)
  simpa [sub_eq_zero] using hm

/-- By telescoping, matching secant bounds give identical increments. -/
lemma of_bounds (h : ∀ s t, s < t → (C s - C t) / (t - s) ∈
    Icc (μ.real (Ioi t)) (μ.real (Ioi s))) :
    Tracks μ C := by
  let G (s : ℝ) := C s - ∫ x, spread s 0 x ∂μ
  have sub (s t : ℝ) : G s - G t = (C s - C t) - ∫ x, spread s t x ∂μ := by
    rw [show spread s t = fun x => spread s 0 x - spread t 0 x from by
      ext; unfold spread; ring, integral_sub (spread_int ..) (spread_int ..)]
    unfold G
    ring
  intro s t hst
  rw [← sub_eq_zero, ← sub, sub_eq_zero]
  apply unique (V := fun s => μ.real (Ioi s)) _ hst
  intro a b hab
  rw [sub]
  have hp := sub_pos.mpr hab
  have hk := h a b hab
  rw [mem_Icc, le_div_iff₀ hp, div_le_iff₀ hp] at hk
  obtain ⟨lo, hi⟩ := spread_bounds (μ := μ) hab.le
  have e : μ.real (Ioi b) * (b - a) ≤ μ.real (Ici b) * (b - a) :=
    mul_le_mul_of_nonneg_right (measureReal_mono Ioi_subset_Ici_self) hp.le
  rw [abs_le]
  constructor <;> linarith [hk.1, hk.2]

end Tracks

/-- Sufficient conditions for the existence of a law of mass `R`, first moment `m`,
with `strike` equal to `C`, and for its reflection equal to `D`. -/
structure PricePair (C D : ℝ → ℝ) (R m : ℝ) : Prop where
  rate : 0 ≤ R
  call_nonneg : 0 ≤ C
  put_nonneg : 0 ≤ D
  anti_call : Antitone C
  anti_put : Antitone D
  parity (s : ℝ) : C s - D (-s) = m - R * s
  cont : Continuous C
  convex : ConvexOn ℝ univ C
  call_tail : Tendsto C atTop (𝓝 0)
  put_tail : Tendsto D atTop (𝓝 0)

namespace PricePair

/-- Minimizer at tilt `r`, for use on the open interval from 0 to `R`. -/
def quant (C : ℝ → ℝ) (r : ℝ) : ℝ :=
  Classical.epsilon fun x => ∀ y, C x + r * x ≤ C y + r * y

def secant (C : ℝ → ℝ) (s t : ℝ) := (C s - C t) / (t - s)

/-- Distribution of minimizers. -/
def law (C : ℝ → ℝ) (R : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 R)).map (quant C)

variable {C D : ℝ → ℝ} {R m r s t : ℝ}

instance : IsFiniteMeasure (law C R) := by unfold law; infer_instance

variable (h : PricePair C D R m)
include h

lemma quant_min (hr : r ∈ Ioo 0 R) :
    ∀ y, C (quant C r) + r * quant C r ≤ C y + r * y := by
  refine Classical.epsilon_spec (p := fun x => ∀ y, C x + r * x ≤ C y + r * y) ?_
  apply (h.cont.add (continuous_const.mul continuous_id')).exists_forall_le' 0
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [cocompact_eq_atBot_atTop, eventually_sup]
  constructor
  · filter_upwards [eventually_le_atBot ((m - C 0) / (R - r))] with x hx
    have hp : 0 ≤ D (-x) := h.put_nonneg _
    linarith [(le_div_iff₀ (sub_pos.mpr hr.2)).mp hx, h.parity x]
  · filter_upwards [eventually_ge_atTop (C 0 / r)] with x hx
    have hp : 0 ≤ C x := h.call_nonneg _
    linarith [(div_le_iff₀ hr.1).mp hx]

lemma quant_anti : AntitoneOn (quant C) (Ioo 0 R) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  linarith [h.quant_min ha (quant C b), h.quant_min hb (quant C a)]

lemma quant_meas : AEMeasurable (quant C) (volume.restrict (Ioo 0 R)) := by
  apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ioo
  apply Antitone.measurable
  exact fun a b hab => h.quant_anti a.2 b.2 hab

lemma law_apply {s : Set ℝ} (hs : MeasurableSet s) :
    law C R s = volume (quant C ⁻¹' s ∩ Ioo 0 R) := by
  rw [law, Measure.map_apply_of_aemeasurable h.quant_meas hs,
    Measure.restrict_apply' measurableSet_Ioo]

lemma mass : (law C R).real univ = R := by
  rw [Measure.real, h.law_apply MeasurableSet.univ, preimage_univ, univ_inter,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal h.rate]

lemma secant_mem (hst : s < t) : secant C s t ∈ Icc 0 R := by
  rw [secant, mem_Icc, le_div_iff₀ (sub_pos.mpr hst), div_le_iff₀ (sub_pos.mpr hst)]
  constructor
  · linarith [h.anti_call hst.le]
  · linarith [h.parity s, h.parity t, h.anti_put (neg_le_neg hst.le)]

lemma secant_adj {u : ℝ} (hst : s < t) (htu : t < u) : secant C t u ≤ secant C s t := by
  unfold secant
  rw [← neg_sub (C u), ← neg_sub (C t) (C s), neg_div, neg_div, neg_le_neg_iff]
  exact h.convex.slope_mono_adjacent trivial trivial hst htu

lemma secant_hi (hst : s < t) (hr : r ∈ Ioo 0 R) (hq : quant C r ≤ s) :
    secant C s t ≤ r := by
  rcases hq.eq_or_lt with rfl | hlt
  · rw [secant, div_le_iff₀ (sub_pos.mpr hst)]
    linarith [h.quant_min hr t]
  · refine (h.secant_adj hlt hst).trans ?_
    rw [secant, div_le_iff₀ (sub_pos.mpr hlt)]
    linarith [h.quant_min hr s]

lemma secant_lo (hst : s < t) (hr : r ∈ Ioo 0 R) (hq : t < quant C r) :
    r ≤ secant C s t := by
  refine le_trans ?_ (h.secant_adj hst hq)
  rw [secant, le_div_iff₀ (sub_pos.mpr hq)]
  linarith [h.quant_min hr t]

/-- Secant bounds vs. quantiles imply matching secant bounds as in `Tracks.of_bounds`. -/
lemma tracks : Tracks (law C R) C := by
  apply Tracks.of_bounds
  intro s t hst
  let p := secant C s t
  have hp : p ∈ Icc 0 R := h.secant_mem hst
  constructor
  · have g : law C R (Ioi t) ≤ ENNReal.ofReal p := by
      rw [h.law_apply measurableSet_Ioi,
        ← show volume (Ioc 0 p) = ENNReal.ofReal p from by rw [Real.volume_Ioc, sub_zero]]
      exact measure_mono fun r hr => ⟨hr.2.1, h.secant_lo hst hr.2 hr.1⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top g).trans_eq (ENNReal.toReal_ofReal hp.1)
  · have g : ENNReal.ofReal p ≤ law C R (Ioi s) := by
      rw [h.law_apply measurableSet_Ioi,
        ← show volume (Ioo 0 p) = ENNReal.ofReal p from by rw [Real.volume_Ioo, sub_zero]]
      apply measure_mono
      intro r hr
      have he : r ∈ Ioo 0 R := ⟨hr.1, hr.2.trans_le hp.2⟩
      exact ⟨lt_of_not_ge fun hn => hr.2.not_ge (h.secant_hi hst he hn), he⟩
    exact (ENNReal.toReal_ofReal hp.1).symm.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) g)

lemma tracks_rev : Tracks (rev (law C R)) D :=
  h.tracks.reverse (by rw [h.mass]; exact h.parity)

lemma call (s : ℝ) : strike (law C R) s = C s :=
  (h.tracks.payoff h.call_nonneg h.call_tail s).2

lemma put (s : ℝ) : strike (rev (law C R)) s = D s :=
  (h.tracks_rev.payoff h.put_nonneg h.put_tail s).2

lemma int : Integrable (fun x => x) (law C R) := by
  have hp := (h.tracks.payoff h.call_nonneg h.call_tail 0).1
  have hn := (h.tracks_rev.payoff h.put_nonneg h.put_tail 0).1.comp_measurable measurable_neg
  apply (hp.sub hn).congr
  filter_upwards with x
  change max (x - 0) 0 - max (-x - 0) 0 = x
  grind

lemma mean : (∫ x, x ∂law C R) = m := by
  have e := Strike.put_call h.int 0
  rw [h.call, h.put, h.parity, mul_zero, mul_zero, sub_zero, sub_zero] at e
  exact e.symm

end OAI.NumberTheory.HeckeWeil.AR.PricePair
