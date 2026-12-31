module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.MixedTent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PulseFT
public import OAI.Analysis.Langlands.AngularSchwartzTransform
import OAI.Analysis.Langlands.PositiveTempered
import OAI.Analysis.Langlands.AngularFourierInversion
import OAI.Analysis.Langlands.SchwartzNorm

/-!
# From a single-frequency lower bound to a measure

Suppose K is a continuous Hermitian kernel such that for all large L, the Fourier
transform of K times the tent of width L is ≥ −C L. Pass to the limit as positive
measures after adding the constant. Obtain a tempered positive measure whose inverse
transform differs from K by an atom at zero.

To avoid growth hypotheses on K we use a compactly supported test profile whose transform
has a polynomial lower bound. This bounds the positive measures uniformly on Schwartz space.
The conclusion includes the formula for any Schwartz test integrable against K.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open MeasureTheory Filter Complex
open scoped Real Topology ComplexConjugate
open scoped ComplexOrder SchwartzMap

/-- `μ - C dt` represents K̂. -/
structure IsTentMeasure (K : ℝ → ℂ) (μ : Measure ℝ) (C : ℝ) : Prop where
  temperate : μ.HasTemperateGrowth
  nonneg : 0 ≤ C
  eq (f : 𝓢(ℝ, ℂ)) : Integrable (fun x => f x * K x) →
    (∫ t, angFT f t ∂μ) - (∫ t, angFT f t * C) =
      2 * (π : ℝ) * ∫ x, f x * K x

lemma integral_angFT_pair {f g : ℝ → ℂ} (hc : Continuous f) (hf : Integrable f)
    (hi : Integrable (angFT f)) (hg : Integrable g) :
    (∫ t, angFT f t * angFT g (-t)) = 2 * (π : ℝ) * ∫ x, f x * g x := by
  let F (t x : ℝ) := angFT f t * (exp (I*(-t)*x) * g x)
  have h : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (hi.norm.mul_prod hg.norm).mono' ?_ (Eventually.of_forall fun p => ?_)
    · unfold Function.uncurry F
      exact hi.aestronglyMeasurable.comp_fst.mul
        (AEStronglyMeasurable.mul (by fun_prop) hg.aestronglyMeasurable.comp_snd)
    · rcases p with ⟨t,x⟩; simp [F, norm_exp]
  have e t : angFT f t * angFT g (-t) = ∫ x, F t x := by
    unfold F; rw [integral_const_mul, angFT_eq_integral g]; simp
  have e' x : (∫ t, F t x) = 2 * (π : ℝ) * (f x * g x) := by
    have e' (t : ℝ) : F t x = (exp (I*((-x : ℝ) : ℂ)*t) • angFT f t) * g x := by
      unfold F; rw [smul_eq_mul, ofReal_neg]; ring_nf
    simp_rw [e', integral_mul_const, ← angFT_eq_integral]
    rw [angFT_inversion hf hi hc.continuousAt]
    simp [real_smul, mul_assoc]
  simp_rw [e, integral_integral_swap h, e', integral_const_mul]

lemma integrable_angFT_mul (g : ℝ → ℂ) {f : ℝ → ℂ} (hi : Integrable f) :
    Integrable (fun t => f t * angFT g (-t)) :=
  hi.mul_bdd ((continuous_angFT _).comp continuous_neg).aestronglyMeasurable
    (Eventually.of_forall fun _ => norm_angFT_le _ _)

lemma pulsePower_integrable {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    Integrable (pulsePower r u) := by
  obtain ⟨C, _, h⟩ := pulsePower_upper hr hu
  refine (integrable_inv_one_add_sq.const_mul C).mono' (by fun_prop)
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (pulsePower_nonneg ..), ← div_eq_mul_inv,
    le_div_iff₀' (by positivity)]
  exact h t

private lemma ultralimit {W : ℝ → ℝ → ℂ}
    (hi : ∀ L (f : 𝓢(ℝ, ℂ)), Integrable (fun t => f t * W L t))
    (hp : ∀ᶠ L in atTop, ∀ t, 0 ≤ W L t)
    {A : ℝ} (hb : ∀ f : 𝓢(ℝ, ℂ), ∀ᶠ L in atTop,
      ‖∫ t, f t * W L t‖ ≤ A * schwartzBound 2 f) :
    ∃ μ : Measure ℝ, μ.HasTemperateGrowth ∧ ∀ (f : 𝓢(ℝ, ℂ)) (z : ℂ),
      Tendsto (fun L => ∫ t, f t * W L t) atTop (𝓝 z) → (∫ t, f t ∂μ) = z := by
  let U := Ultrafilter.of (atTop : Filter ℝ)
  have hU : (U : Filter ℝ) ≤ atTop := Ultrafilter.of_le _
  let I (f : 𝓢(ℝ, ℂ)) L := ∫ t, f t * W L t
  have h f : ∃ z, ‖z‖ ≤ A * schwartzBound 2 f ∧ Tendsto (I f) U (𝓝 z) := by
    simp_rw [← mem_closedBall_zero_iff]
    apply (isCompact_closedBall (0 : ℂ) _).ultrafilter_le_nhds (U.map (I f))
    rw [le_principal_iff]
    exact hU ((hb f).mono fun L hL => mem_closedBall_zero_iff.mpr hL)
  choose T hT hlim using h
  let F : 𝓢(ℝ, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := T
      map_add' := fun f g => tendsto_nhds_unique (hlim _)
        (((hlim f).add (hlim g)).congr (fun L => by
          simp [I, add_mul, integral_add (hi L f) (hi L g)]))
      map_smul' := fun c f => tendsto_nhds_unique (hlim _)
        (((hlim f).const_smul c).congr (fun L => by
          simp [I, mul_assoc, integral_const_mul])) }
  have hF : Continuous F := by
    apply continuous_of_continuousAt_zero F
    rw [ContinuousAt, map_zero]
    refine squeeze_zero_norm (fun f => hT f) ?_
    have h0 := (continuous_const.mul (continuous_schwartzBound 2) :
      Continuous (fun f : 𝓢(ℝ, ℂ) => A * schwartzBound 2 f)).tendsto 0
    simpa using! h0
  obtain ⟨μ, _, hm, he⟩ := measure_of_positive_tempered ⟨F,hF⟩ (by
    intro f hf
    refine ge_of_tendsto (hlim _) ?_
    filter_upwards [hp.filter_mono hU] with L hL
    exact integral_nonneg fun t => mul_nonneg (hf t) (hL t))
  refine ⟨μ, hm, fun f z hz => ?_⟩
  rw [← he]
  exact tendsto_nhds_unique (hlim f) (hz.mono_left hU)

namespace TentLower

def slice (K : ℝ → ℂ) (L x : ℝ) : ℂ :=
  ((tentL L x / L : ℝ) : ℂ) * K x

def density (K : ℝ → ℂ) (C L t : ℝ) : ℂ :=
  angFT (slice K L) (-t) + C

variable {K : ℝ → ℂ}

lemma integrable_slice (h : Continuous K) (L : ℝ) : Integrable (slice K L) := by
  unfold slice
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  exact ((tentL_hasCompactSupport L).comp_left
    (g := fun t => ((t/L : ℝ) : ℂ)) (by simp)).mul_right

lemma integrable_density (C L : ℝ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (fun t => f t * density K C L t) := by
  simp only [density, mul_add]
  exact (integrable_angFT_mul _ hf).add (hf.mul_const _)

lemma density_nonneg (h : TentLower K) (hc : Continuous K) (he : ∀ x, K (-x) = conj (K x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L in atTop, ∀ t, 0 ≤ density K C L t := by
  obtain ⟨A,hA⟩ := h
  refine ⟨max A 0, le_max_right .., ?_⟩
  filter_upwards [eventually_ge_atTop 1] with L hL t
  have hp : 0 < L := by linarith
  have hcj : (fun x => conj (slice K L x)) = (fun x => slice K L (-x)) := by
    ext1 x
    simp [slice, tentL, he]
  have him : (angFT (slice K L) (-t)).im = 0 := by
    rw [← conj_eq_iff_im, ← angFT_conj, hcj, angFT_comp_neg]
  unfold density
  refine ⟨?_, by simp [him]⟩
  rw [zero_re, add_re, ofReal_re]
  suffices -A ≤ (angFT (slice K L) (-t)).re by linarith [le_max_left A 0]
  have hi := ((laplaceIntegrable_I_mul (-t)).mpr (integrable_slice hc L)).integrable
  have e : (angFT (slice K L) (-t)).re =
      (∫ x, tentL L x * (exp (-I*t*x) * K x).re) / L := by
    refine (integral_re hi).symm.trans ?_
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [slice, mul_re]
    ring
  rw [e, le_div_iff₀ hp]
  exact hA L hL t

lemma tendsto_density (hc : Continuous K) (C : ℝ) {f : ℝ → ℂ} (hf : Continuous f)
    (hi : Integrable f) (ha : Integrable (angFT f)) (hk : Integrable (fun x => f x * K x)) :
    Tendsto (fun L => ∫ t, angFT f t * density K C L t) atTop
      (𝓝 (2 * (π : ℝ) * (∫ x, f x * K x) + ∫ t, angFT f t * C)) := by
  simp_rw [density, mul_add, integral_add (integrable_angFT_mul _ ha) (ha.mul_const _),
    integral_angFT_pair hf hi ha (integrable_slice hc _)]
  refine Tendsto.add (Tendsto.const_mul _ ?_) tendsto_const_nhds
  simp_rw [slice, mul_left_comm (f _) _ (K _)]
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ hk.norm
  · refine Eventually.of_forall fun x => ?_
    have h : Tendsto (fun L => tentL L x / L) atTop (𝓝 1) := by
      have ht : Tendsto (fun L => |x| / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      rw [← sub_zero (1:ℝ)]
      refine (tendsto_const_nhds.sub ht).congr' ?_
      filter_upwards [eventually_gt_atTop |x|] with L hL
      rw [tentL, max_eq_left (by linarith), sub_div, div_self (by linarith [abs_nonneg x])]
    simpa using (continuous_ofReal.continuousAt.tendsto.comp h).mul_const (f x*K x)
  · exact Eventually.of_forall fun L => by fun_prop
  · filter_upwards [eventually_gt_atTop 0] with L hL
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg (div_nonneg (tentL_nonneg ..) hL.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hL).mpr (tentL_le hL.le _))

lemma density_power (hc : Continuous K) (C : ℝ) :
    ∃ D, ∀ᶠ L in atTop, ‖∫ t, (pulsePower 1 1 t : ℂ) * density K C L t‖ ≤ D := by
  let f (x : ℝ) := (pulseCorr 1 1 x : ℂ)
  have ha : angFT f = (fun t => (pulsePower 1 1 t : ℂ)) := funext (angFT_pulseCorr 1 1)
  have hf : Continuous f := by unfold f; fun_prop
  have hs := pulseCorr_hasCompactSupportC 1 1
  have ht := tendsto_density hc C hf (hf.integrable_of_hasCompactSupport hs)
    (ha ▸ (pulsePower_integrable zero_lt_one zero_lt_one).ofReal)
    ((hf.mul hc).integrable_of_hasCompactSupport hs.mul_right)
  rw [ha] at ht
  exact ⟨_, ht.norm.eventually (ge_mem_nhds (lt_add_one _))⟩

private lemma density_bound (hc : Continuous K) {C : ℝ} (hp : ∀ᶠ L in atTop, ∀ t, 0 ≤ density K C L t) :
    ∃ A : ℝ, ∀ f : 𝓢(ℝ, ℂ), ∀ᶠ L in atTop,
      ‖∫ t, f t * density K C L t‖ ≤ A * schwartzBound 2 f := by
  obtain ⟨c, hc', hP⟩ := pulsePower_lower zero_lt_one zero_lt_one
  obtain ⟨D, hD⟩ := density_power hc C
  refine ⟨(2^2 * D)/c, fun f => ?_⟩
  let B := 2^2 * schwartzBound 2 f / c
  have hb : 0 ≤ B := by
    have : 0 ≤ schwartzBound 2 f := apply_nonneg ..
    unfold B; positivity
  have hB t : ‖f t‖ ≤ B * pulsePower 1 1 t := by
    have h : (1+t^2)*‖f t‖ ≤ 2^2 * schwartzBound 2 f := by
      have hs := one_add_le_schwartzBound (k := 2) le_rfl (n := 0) (by norm_num) f t
      refine (mul_le_mul_of_nonneg_right (show 1+t^2 ≤ (1+|t|)^2 by
        nlinarith [sq_abs t, abs_nonneg t]) (norm_nonneg _)).trans ?_
      simpa using hs
    unfold B
    rw [div_mul_eq_mul_div, le_div_iff₀' hc']
    exact (mul_le_mul_of_nonneg_right (hP t) (norm_nonneg _)).trans (by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right h (pulsePower_nonneg ..))
  filter_upwards [hp, hD] with L hL hd
  rw [show 2^2 * D/c * schwartzBound 2 f = B*D by unfold B; ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((re_le_norm _).trans hd) hb)
  have hi := integrable_density (K := K) C L (pulsePower_integrable zero_lt_one zero_lt_one).ofReal
  have he := integral_re hi
  change _ = (∫ t, (pulsePower 1 1 t : ℂ) * density K C L t).re at he
  rw [← he, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.re.const_mul B) (Eventually.of_forall fun t => ?_)
  have h : (density K C L t).re = ‖density K C L t‖ := by
    have h' := hL t
    conv_rhs => rw [← conj_eq_iff_re.mp (conj_eq_iff_im.mpr h'.2.symm)]
    rw [norm_real, Real.norm_of_nonneg h'.1]
  simpa [mul_re, h, mul_assoc] using mul_le_mul_of_nonneg_right (hB t) (norm_nonneg (density K C L t))

theorem exists_measure (h : TentLower K) (hc : Continuous K) (he : ∀ x, K (-x) = conj (K x)) :
    ∃ μ C, IsTentMeasure K μ C := by
  obtain ⟨C,hC,hp⟩ := h.density_nonneg hc he
  obtain ⟨_,hb⟩ := density_bound hc hp
  obtain ⟨μ,hμ,he⟩ := ultralimit (fun L f => integrable_density C L f.integrable) hp hb
  refine ⟨μ,C,hμ,hC,fun f hi => sub_eq_iff_eq_add.mpr ?_⟩
  have ht := tendsto_density hc C f.continuous f.integrable (integrable_angFT_schwartz f) hi
  exact he (angFTCLM f) _ ht

end TentLower
end OAI.NumberTheory.Langlands.ArithmeticIntersections
