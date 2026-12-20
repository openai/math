module

public import OAI.NumberTheory.HeckeWeil.AR.CallLaw
public import OAI.NumberTheory.HeckeWeil.AR.Area

/-!
# Scalar strike transform

Finite-measure uniqueness, dominance and second moment.

Includes proof of `StrikeAPI`. Uniqueness is by tail masses via left derivatives.
Under equal-mass and equal-mean assumptions, strike dominance implies superiority
in second moment; strict dominance at any strike makes that superiority strict when
second moments are finite, by the area formula.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Strike

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s t u : ℝ}

lemma payoff (hμ : Integrable (fun x => x) μ) (s : ℝ) :
    Integrable (fun x => max (x - s) 0) μ :=
  (hμ.sub (integrable_const s)).sup (integrable_const 0)

lemma nonneg (μ : Measure ℝ) (s : ℝ) : 0 ≤ strike μ s :=
  integral_nonneg fun _ => le_max_right ..

lemma ae_le_iff (hμ : Integrable (fun x => x) μ) (s : ℝ) :
    strike μ s = 0 ↔ ∀ᵐ x ∂μ, x ≤ s := by
  rw [strike, integral_eq_zero_iff_of_nonneg (f := fun x => max (x - s) 0)
    (fun _ => le_max_right ..) (payoff hμ _)]
  exact eventually_congr (.of_forall fun _ => max_eq_right_iff.trans sub_nonpos)

/-- Call spread payoff. -/
def spread (s t x : ℝ) := max (x - s) 0 - max (x - t) 0

lemma abs_spread (s t x : ℝ) : |spread s t x| ≤ |t - s| :=
  (abs_max_sub_max_le_abs ..).trans_eq (congrArg abs (by abel))

lemma spread_nonneg (h : s ≤ t) (x : ℝ) : 0 ≤ spread s t x :=
  sub_nonneg.mpr (max_le_max (sub_le_sub_left h x) le_rfl)

lemma spread_eq_zero (h : s ≤ t) {x : ℝ} (hx : x ≤ s) : spread s t x = 0 := by
  rw [spread, max_eq_right (sub_nonpos.mpr hx),
    max_eq_right (sub_nonpos.mpr (hx.trans h)), sub_self]

lemma spread_eq_sub (h : s ≤ t) {x : ℝ} (hx : t ≤ x) : spread s t x = t - s := by
  rw [spread, max_eq_left (sub_nonneg.mpr (h.trans hx)), max_eq_left (sub_nonneg.mpr hx)]
  abel

lemma spread_int (s t : ℝ) : Integrable (spread s t) μ :=
  .of_bound (by unfold spread; fun_prop) _ (.of_forall fun x =>
    by rw [Real.norm_eq_abs]; exact abs_spread s t x)

lemma strike_sub (hμ : Integrable (fun x => x) μ) (s t : ℝ) :
    strike μ s - strike μ t = ∫ x, spread s t x ∂μ :=
  (integral_sub (payoff hμ _) (payoff hμ _)).symm

lemma spread_bounds (h : s ≤ t) :
    (∫ x, spread s t x ∂μ) ∈ Icc (μ.real (Ici t) * (t - s)) (μ.real (Ioi s) * (t - s)) := by
  constructor
  · rw [← smul_eq_mul, ← integral_indicator_const _ measurableSet_Ici]
    apply integral_mono ((integrable_const _).indicator measurableSet_Ici) (spread_int ..)
    intro x
    rw [indicator_apply]
    split_ifs with hx
    · exact (spread_eq_sub h hx).ge
    · exact spread_nonneg h x
  · rw [← smul_eq_mul, ← integral_indicator_const _ measurableSet_Ioi]
    apply integral_mono (spread_int ..) ((integrable_const _).indicator measurableSet_Ioi)
    intro x
    rw [indicator_apply]
    split_ifs with hx
    · exact (le_abs_self _).trans ((abs_spread ..).trans_eq (abs_of_nonneg (sub_nonneg.mpr h)))
    · exact (spread_eq_zero h (not_lt.mp hx)).le

lemma secant (hμ : Integrable (fun t => t) μ) (h : s < t) :
    (strike μ s - strike μ t) / (t - s) ∈ Icc (μ.real (Ici t)) (μ.real (Ioi s)) := by
  rw [strike_sub hμ, mem_Icc, le_div_iff₀ (sub_pos.mpr h), div_le_iff₀ (sub_pos.mpr h)]
  exact spread_bounds h.le

/-- Left derivative up to sign: closed tail mass. -/
lemma slope_left (hμ : Integrable (fun x => x) μ) (t : ℝ) :
    Tendsto (fun s => (strike μ s - strike μ t) / (t - s)) (𝓝[<] t)
      (𝓝 (μ.real (Ici t))) := by
  rw [show μ.real (Ici t) = ∫ x, (Ici t).indicator (fun _ => (1 : ℝ)) x ∂μ from
    by rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one]]
  simp only [strike_sub hμ, ← integral_div]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun s => ((spread_int ..).div_const _).1) _ (integrable_const _)
  · apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    rcases lt_or_ge x t with h | h
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with s hs hs'
      rw [indicator_of_notMem (mt mem_Ici.mp h.not_ge), spread_eq_zero
        (le_of_lt hs) (le_of_lt hs'), zero_div]
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [indicator_of_mem (mem_Ici.mpr h), spread_eq_sub (le_of_lt hs) h,
        div_self (sub_pos.mpr hs).ne']
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_div, div_le_one (abs_pos.mpr (sub_pos.mpr hs).ne')]
    exact abs_spread ..

lemma ext (hμ : Integrable (fun t => t) μ) (hν : Integrable (fun t => t) ν)
    (h : ∀ s, strike μ s = strike ν s) :
    μ = ν := by
  apply Measure.ext_of_Ici
  intro t
  rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν)]
  congr 1
  apply tendsto_nhds_unique (slope_left hμ _)
  simpa only [h] using slope_left hν t

lemma continuous (hμ : Integrable (fun t => t) μ) : Continuous (strike μ) := by
  apply LipschitzWith.continuous (K := ⟨μ.real univ, measureReal_nonneg⟩)
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq, Real.dist_eq, strike_sub hμ, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x, ‖spread s t x‖ ∂μ := norm_integral_le_integral_norm ..
    _ ≤ ∫ _x, |t - s| ∂μ := integral_mono (spread_int ..).norm (integrable_const _)
      (fun x => (Real.norm_eq_abs _).trans_le (abs_spread ..))
    _ = _ := by rw [integral_const, abs_sub_comm]; rfl

omit [IsFiniteMeasure μ] in
lemma strike_map {f : ℝ → ℝ} (hf : Measurable f) (s : ℝ) :
    strike (μ.map f) s = ∫ x, max (f x - s) 0 ∂μ :=
  integral_map hf.aemeasurable (by fun_prop)

omit [IsFiniteMeasure μ] in
lemma int_map {f : ℝ → ℝ} (hf : Integrable f μ) :
    Integrable (fun x => x) (μ.map f) :=
  (integrable_map_measure (by fun_prop) hf.aemeasurable).mpr hf

/-- Reflected image. -/
abbrev rev (μ : Measure ℝ) : Measure ℝ := μ.map (fun x => -x)

omit [IsFiniteMeasure μ] in
lemma rev_int (hμ : Integrable (fun x => x) μ) : Integrable (fun x => x) (rev μ) :=
  int_map hμ.neg

lemma put (hμ : Integrable (fun x => x) μ) (s : ℝ) :
    Integrable (fun x => max (-x - s) 0) μ :=
  (hμ.neg.sub (integrable_const s)).sup (integrable_const 0)

lemma put_call (hμ : Integrable (fun x => x) μ) (s : ℝ) :
    strike μ s - strike (rev μ) (-s) = (∫ x, x ∂μ) - μ.real univ * s := by
  rw [strike_map measurable_neg, strike, ← integral_sub (payoff hμ _) (put hμ _),
    ← smul_eq_mul, ← integral_const, ← integral_sub hμ (integrable_const _)]
  apply integral_congr_ae
  filter_upwards with x
  grind

lemma abs_moment (hμ : Integrable (fun x => x) μ) :
    (∫ x, |x| ∂μ) = strike μ 0 + strike (rev μ) 0 := by
  rw [strike_map measurable_neg, strike, ← integral_add (payoff hμ _) (put hμ _)]
  apply integral_congr_ae
  filter_upwards with x
  grind

/-- Twice the symmetrized price; integral over positive strikes gives quadratic moment. -/
def both (μ : Measure ℝ) (s : ℝ) := 2 * (strike μ s + strike (rev μ) s)

lemma both_cont (hμ : Integrable (fun x => x) μ) : Continuous (both μ) :=
  continuous_const.mul ((continuous hμ).add (continuous (rev_int hμ)))

lemma both_nonneg (μ : Measure ℝ) (s : ℝ) : 0 ≤ both μ s :=
  mul_nonneg (by norm_num) (add_nonneg (nonneg ..) (nonneg ..))

lemma triangle_int (x : ℝ) :
    (∫⁻ s in Ioi 0, ENNReal.ofReal (2 * (|x| - s))) = ENNReal.ofReal (x ^ 2) := by
  calc
    _ = ∫⁻ s in Ioi 0,
        (Ioc 0 |x|).indicator (fun y => ENNReal.ofReal (2 * (|x| - y))) s := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          rw [indicator_apply]
          split_ifs with h
          · rfl
          · have : |x| < s := lt_of_not_ge fun he => h ⟨hs, he⟩
            exact ENNReal.ofReal_of_nonpos (by linarith)
    _ = ENNReal.ofReal (∫ s in Ioc 0 |x|, 2 * (|x| - s)) := by
      rw [lintegral_indicator measurableSet_Ioc,
        Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
      symm
      apply ofReal_integral_eq_lintegral_ofReal
      · exact Continuous.integrableOn_Ioc (by fun_prop)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact mul_nonneg (by norm_num) (sub_nonneg.mpr hs.2)
    _ = _ := by
      rw [← intervalIntegral.integral_of_le (abs_nonneg x),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
        intervalIntegral.integral_const, smul_eq_mul, integral_id]
      · congr 1
        linarith [sq_abs x]
      · exact continuous_const.intervalIntegrable ..
      · exact continuous_id.intervalIntegrable ..

lemma both_ennreal (hμ : Integrable (fun x => x) μ) (hs : 0 ≤ s) :
    ENNReal.ofReal (both μ s) = ∫⁻ x, ENNReal.ofReal (2 * (|x| - s)) ∂μ := by
  rw [both, strike_map measurable_neg, strike,
    ← integral_add (payoff hμ _) (put hμ _), ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal]
  · apply lintegral_congr
    intro x
    rcases le_total s |x| with h | h
    · congr 1
      grind
    · rw [ENNReal.ofReal_of_nonpos, ENNReal.ofReal_of_nonpos] <;> grind
  · exact ((payoff hμ _).add (put hμ _)).const_mul _
  · exact .of_forall fun _ => mul_nonneg (by norm_num) (add_nonneg
      (le_max_right ..) (le_max_right ..))

/-- Area formula (unnormalized). -/
lemma sq_ennreal (hμ : Integrable (fun x => x) μ) :
    (∫⁻ s in Ioi 0, ENNReal.ofReal (both μ s)) =
      ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ := by
  simp only [← triangle_int]
  rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact both_ennreal hμ (le_of_lt hs)

lemma sq_integrable_iff (hμ : Integrable (fun x => x) μ) :
    Integrable (fun x => x ^ 2) μ ↔ IntegrableOn (both μ) (Ioi 0) := by
  have e : HasFiniteIntegral (fun x => x ^ 2) μ ↔
      HasFiniteIntegral (both μ) (volume.restrict (Ioi 0)) := by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _),
      hasFiniteIntegral_iff_ofReal (.of_forall (both_nonneg μ)), sq_ennreal hμ]
  exact ⟨fun h => ⟨(both_cont hμ).aestronglyMeasurable, e.mp h.2⟩,
    fun h => ⟨by fun_prop, e.mpr h.2⟩⟩

lemma of_sq (hμ : Integrable (fun x => x ^ 2) μ) : Integrable (fun x => x) μ := by
  apply (hμ.add (integrable_const 1)).mono' (by fun_prop)
  filter_upwards with x
  change ‖x‖ ≤ x ^ 2 + 1
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs x, sq_nonneg (|x| - 1)]

lemma both_integrable (hμ : Integrable (fun x => x ^ 2) μ) :
    IntegrableOn (both μ) (Ioi 0) := (sq_integrable_iff (of_sq hμ)).mp hμ

lemma sq_integral (hμ : Integrable (fun x => x ^ 2) μ) :
    (∫ x, x ^ 2 ∂μ) = ∫ s in Ioi 0, both μ s := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => sq_nonneg x) hμ.1,
    integral_eq_lintegral_of_nonneg_ae (.of_forall (both_nonneg μ)) (both_integrable hμ).1,
    sq_ennreal (of_sq hμ)]

/-- Strict quadratic superiority unless laws coincide. -/
lemma dominance (hμ : Integrable (fun t => t ^ 2) μ) (hν : Integrable (fun t => t ^ 2) ν)
    (h₀ : μ.real univ = ν.real univ) (h₁ : (∫ t, t ∂μ) = ∫ t, t ∂ν)
    (h : ∀ s, strike μ s ≤ strike ν s) :
    μ = ν ∨ (∫ t, t ^ 2 ∂μ) < ∫ t, t ^ 2 ∂ν := by
  have hm := of_sq hμ
  have hn := of_sq hν
  have id (s : ℝ) : both ν s - both μ s =
      2 * ((strike ν s - strike μ s) + (strike ν (-s) - strike μ (-s))) := by
    have e := put_call hm (-s)
    have f := put_call hn (-s)
    rw [h₀, h₁] at e
    rw [neg_neg] at e f
    unfold both
    linarith
  have hg : both μ ≤ both ν := fun s => by linarith [id s, h s, h (-s)]
  rw [sq_integral hμ, sq_integral hν]
  have p := both_integrable hμ
  have q := both_integrable hν
  refine (integral_mono p q hg).eq_or_lt.imp_left fun e => ?_
  have e' := Measure.eqOn_open_of_ae_eq
    ((integral_eq_iff_of_ae_le p q (.of_forall hg)).mp e) isOpen_Ioi
    (both_cont hm).continuousOn (both_cont hn).continuousOn
  have E := e'.closure (both_cont hm) (both_cont hn)
  rw [closure_Ioi] at E
  refine ext hm hn fun s => ?_
  rcases le_total 0 s with r | r
  · linarith [id s, E (mem_Ici.mpr r), h s, h (-s)]
  · have g := id (-s)
    rw [neg_neg] at g
    linarith [E (mem_Ici.mpr (neg_nonneg.mpr r)), h s, h (-s)]

end Strike

lemma strikeAPI : StrikeAPI where
  strike_ext := Strike.ext
  strike_secant h _ _ := Strike.secant h
  strike_dominance := Strike.dominance

end OAI.NumberTheory.HeckeWeil.AR
