module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Phase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Reads.Law

/-!
# Statistics and spectra

`statistics` proves the statistics assuming the phase expansion in L²
and the two readings, for R and W. This file carries out the Fourier
analysis on the compact phase group. We don't need Haar on a product
of copies of Ω or a countable base: pair the L² expansion against a fixed test,
compute the coefficient, and deduce the covariance (`autoCorr_series`).
This is itself an absolutely convergent Fourier series; it gives the
long-interval Fourier coefficients of the window variance. And we obtain
the long-interval Fourier coefficients of the original functions by joint
sampling with an individual continuous character. Then we prove
`from_variance` and `from_window` by uniqueness of the limits, as needed for
the isogeny applications.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window

open BSDSpec Abelian BSDSpec.Sonar Windows
open MeasureTheory Filter Set
open scoped ENNReal Topology ComplexConjugate

variable {m : ℂ → ℝ}

private theorem Z_two (hm : Phases m) : MemLp (Z m) 2 μ :=
  hm.moments 2 (by norm_num) (by simp)

private theorem coord_two (t : ℝ) :
    MemLp (fun ω => conj (coord t ω)) 2 μ :=
  (Complex.continuous_conj.comp (continuous_coord t)).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Pair against an L² function and expand. -/
private theorem expansion (hm : Phases m) (u : Ω) {f : Ω → ℂ} (hf : MemLp f 2 μ) :
    HasSum (fun t => amplitude m t * coord t u * ∫ ω, coord t ω * f ω ∂μ)
      (∫ ω, Z m (ω * u) * f ω ∂μ) := by
  let sh := fun ω => ω * u
  have hsh : MeasurePreserving sh μ μ := measurePreserving_mul_right _ _
  let b := fun ω => (Z m ω : ℂ)
  have hb : MemLp b 2 μ := (Z_two hm).ofReal
  have hterm (t : ℝ) : MemLp (lineTerm m t) 2 μ :=
    (continuous_const.mul (continuous_coord t)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let g := fun (s : Finset ℝ) ω => ∑ t ∈ s, lineTerm m t ω
  have hg (s) : MemLp (g s) 2 μ := memLp_finsetSum _ (fun t _ => hterm t)
  have hlim : Tendsto (fun s => eLpNorm (g s ∘ sh * f - b ∘ sh * f) 1 μ) atTop (𝓝 0) := by
    have hup := ENNReal.Tendsto.mul_const (hm.series 2 (by norm_num) (by simp)) (.inr hf.eLpNorm_ne_top)
    rw [zero_mul] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun _ => bot_le) (fun s => ?_)
    rw [eLpNorm_sub_comm, ← sub_mul]
    have hsub := (hb.sub (hg s))
    change _ ≤ eLpNorm (b - g s) 2 μ * _
    rw [← eLpNorm_comp_measurePreserving hsub.aestronglyMeasurable hsh]
    rw [show (b ∘ sh - g s ∘ sh) * f = ((b - g s) ∘ sh) • f from funext (fun _ => rfl)]
    exact eLpNorm_smul_le_mul_eLpNorm
      (hsub.comp_measurePreserving hsh).aestronglyMeasurable hf.aestronglyMeasurable
  have hg' (s) := ((hg s).comp_measurePreserving hsh).integrable_mul hf
  have ht := tendsto_integral_of_L1' (b ∘ sh * f) (.of_forall hg') hlim
  refine ht.congr (fun s => ?_)
  change (∫ ω, (∑ t ∈ s, lineTerm m t (ω * u)) * f ω ∂μ) = _
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ (fun t _ => ?_)]
  · refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [← integral_const_mul]
    simp only [lineTerm, coord_mul, amplitude]
    congr 1; ext ω; ring
  · exact ((hterm t).comp_measurePreserving hsh).integrable_mul hf

private theorem orthogonal (s t : ℝ) :
    (∫ ω, coord s ω * conj (coord t ω) ∂μ) = if s = t then 1 else 0 := by
  simp_rw [← coord_neg, ← coord_add, integral_coord, ← sub_eq_add_neg, sub_eq_zero]

private theorem Z_coeff (hm : Phases m) (u : Ω) (t : ℝ) :
    (∫ ω, Z m (ω * u) * conj (coord t ω) ∂μ) = amplitude m t * coord t u := by
  rw [← (expansion hm u (coord_two t)).tsum_eq]
  simp_rw [orthogonal]
  simp

private def autoCorr (m : ℂ → ℝ) (u : Ω) : ℝ :=
  ∫ ω, Z m (ω * u) * Z m ω ∂μ

private theorem autoCorr_series (hm : Phases m) (u : Ω) :
    HasSum (fun t => power m t * coord t u) (autoCorr m u : ℂ) := by
  rw [autoCorr, ← integral_complex_ofReal]
  simp only [Complex.ofReal_mul]
  have ht (t : ℝ) : (∫ ω, coord t ω * Z m ω ∂μ) = conj (amplitude m t) := by
    simpa [← integral_conj, mul_comm] using congrArg conj (Z_coeff hm 1 t)
  have h := expansion hm u (show MemLp (fun ω => (Z m ω : ℂ)) 2 μ from (Z_two hm).ofReal)
  simp_rw [ht] at h
  refine h.congr_fun (fun t => ?_)
  symm
  rw [mul_right_comm]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp [amplitude, power, div_pow]

private theorem summable (hm : Phases m) : Summable (power m) := by
  simpa using (Complex.reCLM.hasSum (autoCorr_series hm 1)).summable

private theorem covariance_eq (hm : Phases m) (h : ℝ) :
    autoCorr m (phase h) = covariance m h := by
  simpa [coord_phase, Complex.exp_re, covariance] using
    (Complex.reCLM.hasSum (autoCorr_series hm (phase h))).tsum_eq.symm

private theorem autoCorr_cont (hm : Phases m) : Continuous (autoCorr m) := by
  suffices Continuous (fun u => (autoCorr m u : ℂ)) from Complex.continuous_re.comp this
  simp_rw [← (autoCorr_series hm _).tsum_eq]
  exact continuous_tsum (fun t => continuous_const.mul (continuous_coord t))
    (summable hm).norm (fun _ _ => by simp)

private theorem integrate_series {b : ℝ → ℝ} (hb : Summable b)
    {F : ℝ → Ω → ℂ} {f : Ω → ℂ} (hc : ∀ t, Continuous (F t)) (hle : ∀ t u, ‖F t u‖ ≤ b t)
    (h : ∀ u, HasSum (fun t => F t u) (f u)) :
    HasSum (fun t => ∫ u, F t u ∂μ) (∫ u, f u ∂μ) := by
  let s := Function.support b
  have : Countable s := hb.countable_support.to_subtype
  have hz (t) (ht : b t = 0) (u) : F t u = 0 := by simpa [ht] using hle t u
  refine (hasSum_subtype_iff_of_support_subset (s := s) ?_).mp ?_
  · intro t ht hz'
    exact ht (by simp [hz t hz'])
  · refine hasSum_integral_of_dominated_convergence (fun t : s => fun _ => b t)
      (F := F ∘ Subtype.val)
      (fun t => (hc t).aestronglyMeasurable)
      (fun t => .of_forall (hle t)) (.of_forall fun _ => hb.subtype _) (integrable_const _)
      (.of_forall fun u => ?_)
    exact (hasSum_subtype_iff_of_support_subset (fun t ht he => ht (hz t he _))).mpr (h u)

private theorem autoCorr_coeff (hm : Phases m) (t : ℝ) :
    (∫ u, autoCorr m u * conj (coord t u) ∂μ) = power m t := by
  let F := fun s u => power m s * coord s u * conj (coord t u)
  rw [← (integrate_series (summable hm).norm (F := F) (fun s =>
      (continuous_const.mul (continuous_coord s)).mul
        (Complex.continuous_conj.comp (continuous_coord t)))
    (fun s u => by simp [F]) (fun u => (autoCorr_series hm u).mul_right _)).tsum_eq]
  simp [F, mul_assoc, integral_const_mul, orthogonal]

section

variable {E : Type} [MetricSpace E]

/-- Filter for starts and lengths. -/
private def long : Filter (ℝ × ℝ) := atTop ×ˢ 𝓟 (Ici 1)

private instance : long.NeBot := by
  have : (𝓟 (Ici (1:ℝ))).NeBot := by simp
  unfold long; infer_instance

private theorem along {s : ℝ → ℝ → E} {c : E} :
    Along s c ↔ Tendsto (fun p => s p.2 p.1) long (𝓝 c) := by
  simp [Along, Metric.tendsto_nhds, long, eventually_prod_principal_iff]

private theorem uniq {s : ℝ → ℝ → E} {c d : E} (hc : Along s c) (hd : Along s d) :
    c = d := tendsto_nhds_unique (along.mp hc) (along.mp hd)

end

section
variable {x : ℝ → ℝ} {z : Ω → ℝ}

private theorem avg_of (h : Samples x z) : Along (avg x) (∫ ω, z ω ∂μ) :=
  (h.tests id continuous_id ⟨1,1,fun v => by simp⟩).2.2

private theorem variance_of (h : Samples x z) :
    LimVariance x ((∫ ω, (z ω)^2 ∂μ) - (∫ ω, z ω ∂μ)^2) := by
  have h2 : Along (avg (fun y => (x y)^2)) (∫ ω, (z ω)^2 ∂μ) :=
    (h.tests (· ^ 2) (continuous_id.pow 2) ⟨1,2,fun v => by
      rw [abs_pow, one_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simp) _⟩).2.2
  exact along.mpr ((along.mp h2).sub ((along.mp (avg_of h)).pow 2))

private theorem complex_test {E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    {x' : ℝ → E} {z' : Ω → E} (h : Samples x' z')
    {F : E → ℂ} (hf : Continuous F) (hb : ∀ v, ‖F v‖ ≤ (1+‖v‖)^2) :
    Along (fun a L => (∫ y in a..a+L, F (x' y)) / (L : ℂ)) (∫ ω, F (z' ω) ∂μ) := by
  obtain ⟨ir,hr,tr⟩ := h.tests (fun v => (F v).re) (Complex.continuous_re.comp hf)
    ⟨1,2,fun v => (Complex.abs_re_le_norm _).trans (by rw [one_mul]; exact hb v)⟩
  obtain ⟨ii,hi,ti⟩ := h.tests (fun v => (F v).im) (Complex.continuous_im.comp hf)
    ⟨1,2,fun v => (Complex.abs_im_le_norm _).trans (by rw [one_mul]; exact hb v)⟩
  change Along (fun a L => (∫ y in a..a+L, (F (x' y)).re)/L) _ at tr
  change Along (fun a L => (∫ y in a..a+L, (F (x' y)).im)/L) _ at ti
  replace tr := (along.mp tr).ofReal
  replace ti := (along.mp ti).ofReal
  have tt := tr.add (ti.mul_const Complex.I)
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
    ← integral_add hr.ofReal (hi.ofReal.mul_const _)] at tt
  simp only [Complex.re_add_im] at tt
  refine along.mpr (tt.congr' (eventually_prod_principal_iff.mpr ?_))
  filter_upwards [eventually_ge_atTop 0] with L hL a ha
  have ha' : a ≤ a + L := le_add_of_nonneg_right hL
  have cast {f : ℝ → ℝ} (h : IntervalIntegrable f volume a (a+L)) :
      IntervalIntegrable (fun y => (f y : ℂ)) volume a (a+L) :=
    ⟨h.1.ofReal,h.2.ofReal⟩
  rw [Complex.ofReal_div, Complex.ofReal_div, div_mul_eq_mul_div, ← add_div,
    ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add
      (cast (ir _ _ ha ha')) ((cast (ii _ _ ha ha')).mul_const _)]
  simp only [Complex.re_add_im]

private theorem coeff (h : Reads x z) (t : ℝ) :
    Coefficient x t (∫ ω, z ω * conj (coord t ω) ∂μ) := by
  have hw : Reads (wave t) (coord t) := by
    unfold wave
    simpa [coord_phase] using reads_of_continuous (continuous_coord t)
  exact complex_test (h.prodMk hw).samples
    (F := fun p : ℝ × ℂ => p.1 * conj p.2)
    ((Complex.continuous_ofReal.comp continuous_fst).mul (Complex.continuous_conj.comp continuous_snd))
    (fun v => by
      rw [norm_mul, Complex.norm_real, RCLike.norm_conj, sq, Prod.norm_def]
      exact mul_le_mul (le_add_of_nonneg_of_le zero_le_one (le_max_left ..))
        (le_add_of_nonneg_of_le zero_le_one (le_max_right ..)) (norm_nonneg _)
        (by positivity))

end

private theorem coeff_var (hm : Phases m) {t : ℝ} (ht : t ≠ 0) :
    Coefficient (variance m) t (-2 * (power m t : ℂ)) := by
  let k := covariance m 0
  have rv : Reads (variance m) (fun u => 2 * (k - autoCorr m u)) := by
    simp_rw [show variance m = fun y => 2 * (k - autoCorr m (phase y)) by
      ext; rw [variance, covariance_eq hm]]
    exact reads_of_continuous (continuous_const.mul (continuous_const.sub (autoCorr_cont hm)))
  have iq := (coord_two t).integrable (by norm_num)
  have ic : MemLp (autoCorr m) 2 μ :=
    (autoCorr_cont hm).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  convert coeff rv t using 1
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub, mul_assoc, sub_mul]
  rw [integral_const_mul, integral_sub (iq.const_mul _) ?_,
    autoCorr_coeff hm, integral_const_mul, integral_conj, integral_coord]
  simp [ht]
  exact ic.ofReal.integrable_mul (coord_two t)

private theorem mean (hm : Phases m) (u : Ω) : (∫ ω, Z m (ω * u) ∂μ) = 0 := by
  simpa [amplitude, integral_complex_ofReal] using Z_coeff hm u 0

variable {K : Type} [Field K] [NumberField K] {A : Points K}

omit [NumberField K] in
private theorem window_coeff (hm : Phases m) {t : ℝ} (ht : t ≠ 0) (h : ℝ) :
    (∫ ω, windowLaw A m h ω * conj (coord t ω) ∂μ) = (wave t h - 1) * amplitude m t := by
  have i₁ : Integrable (fun ω => Z m ω * conj (coord t ω)) μ :=
    (Z_two hm).ofReal.integrable_mul (coord_two t)
  have i₂ : Integrable (fun ω => Z m (ω * phase h) * conj (coord t ω)) μ :=
    ((Z_two hm).comp_measurePreserving
      (measurePreserving_mul_right _ _)).ofReal.integrable_mul (coord_two t)
  have eq : (∫ ω, Z m ω * conj (coord t ω) ∂μ) = amplitude m t := by simpa using Z_coeff hm 1 t
  simp only [windowLaw, increment, Complex.ofReal_add, Complex.ofReal_sub, add_mul, sub_mul]
  rw [integral_add, integral_sub i₂ i₁, Z_coeff hm, eq, integral_const_mul, integral_conj,
    integral_coord, _root_.ite_eq_right ht, coord_phase, wave]
  · rw [map_zero]
    ring
  · exact ((coord_two t).integrable (by norm_num)).const_mul _
  · exact i₂.sub i₁

private theorem second (hm : Phases m) :
    (∫ ω, Z m ω ^ 2 ∂μ) = covariance m 0 := by
  simpa [autoCorr, sq] using covariance_eq hm 0

private theorem window_moments (hm : Phases m) (h : ℝ)
    (hw : Samples (window A h) (windowLaw A m h)) :
    Along (avg (window A h)) (A.rank * h) ∧ LimVariance (window A h) (variance m h) := by
  let X := fun ω => Z m (ω * phase h)
  let D := increment (Z m) h
  let b : ℝ := A.rank * h
  have i₁ := Z_two hm
  have i₂ : MemLp X 2 μ := i₁.comp_measurePreserving (measurePreserving_mul_right _ _)
  have iD : MemLp D 2 μ := i₂.sub i₁
  have hD : (∫ ω, D ω ∂μ) = 0 := by
    rw [show D = fun ω => X ω - Z m ω from rfl,
      integral_sub (i₂.integrable (by norm_num)) (i₁.integrable (by norm_num))]
    exact sub_eq_zero.mpr (integral_mul_right_eq_self (Z m) (phase h))
  have hw₁ : (∫ ω, windowLaw A m h ω ∂μ) = b := by
    change (∫ ω, b + D ω ∂μ) = b
    rw [integral_add (integrable_const _) (iD.integrable (by norm_num)), hD]
    simp
  constructor
  · change Along _ b
    exact hw₁ ▸ avg_of hw
  have sqI {f : Ω → ℝ} (hf : MemLp f 2 μ) : Integrable (fun ω => f ω ^ 2) μ := by
    simp only [sq]; exact hf.integrable_mul hf
  have vd : (∫ ω, D ω ^ 2 ∂μ) = variance m h := by
    have cov : (∫ ω, X ω * Z m ω ∂μ) = covariance m h := covariance_eq hm h
    have sx : (∫ ω, X ω ^ 2 ∂μ) = (∫ ω, Z m ω ^ 2 ∂μ) :=
      integral_mul_right_eq_self (fun ω => Z m ω ^ 2) _
    rw [show (fun ω => D ω ^ 2) = fun ω => (X ω ^ 2 + Z m ω ^ 2) - 2 * (X ω * Z m ω)
        by ext ω; change (X ω - Z m ω)^2 = _; ring,
      integral_sub, integral_add (sqI i₂) (sqI i₁), sx, second hm, integral_const_mul,
      cov, variance]
    · ring
    · exact (sqI i₂).add (sqI i₁)
    · exact (i₂.integrable_mul i₁).const_mul _
  convert variance_of hw using 1
  rw [hw₁, show (fun ω => windowLaw A m h ω ^ 2) =
      fun ω => b^2 + 2*b*D ω + D ω ^ 2 by ext ω; exact add_sq b (D ω)]
  have i₃ := (iD.integrable (by norm_num)).const_mul (2*b)
  rw [integral_add _ (sqI iD), integral_add (integrable_const _) i₃, vd,
    integral_const_mul, hD, integral_const]
  · simp
  · exact (integrable_const _).add i₃

/-- The statistics follow as soon as we have the phase expansion and the two
readings (which give not just samples but joint samples, e.g., with any phase). -/
public theorem statistics (hm : Phases m)
    (he : Reads (error A) (Z m)) (hw : ∀ h : ℝ, 0 < h → Reads (window A h) (windowLaw A m h)) :
    Statistics A m := by
  have m0 : (∫ ω, Z m ω ∂μ) = 0 := by simpa using mean hm 1
  exact {
    phases := hm
    law := he.samples
    law_window h hh := (hw h hh).samples
    summable := summable hm
    covariance_eq := covariance_eq hm
    avg_error := by simpa [m0] using avg_of he.samples
    avg_window h hh := (window_moments hm h (hw h hh).samples).1
    variance_error := by simpa [second hm, m0] using variance_of he.samples
    variance_window h hh := (window_moments hm h (hw h hh).samples).2
    continuous_variance := by
      unfold variance
      simp_rw [← covariance_eq hm]
      exact continuous_const.mul (continuous_const.sub ((autoCorr_cont hm).comp continuous_phase))
    coeff_variance _ ht := coeff_var hm ht
    coeff_error t := by
      convert coeff he t using 1
      simpa using (Z_coeff hm 1 t).symm
    coeff_window h t hh ht := by rw [← window_coeff (A := A) hm ht]; exact coeff (hw h hh) t
  }

private theorem var_even (m : ℂ → ℝ) (y : ℝ) : variance m (-y) = variance m y := by
  simp [variance, covariance]

variable {L : Type} [Field L] [NumberField L] {B : Points L} {n : ℂ → ℝ}

/-- The window variances determine absolute values of the noncentral critical-line marks. -/
public theorem from_variance (ha : Statistics A m) (hb : Statistics B n)
    {v : ℝ → ℝ} (h : WindowVariance A v) (k : WindowVariance B v)
    (t : ℝ) (ht : t ≠ 0) :
    |m (t * Complex.I)| = |n (t * Complex.I)| := by
  have he : variance m = variance n := by
    have hp (y : ℝ) (hy : 0 < y) : variance m y = variance n y :=
      (uniq (ha.variance_window y hy) (h y hy)).trans (uniq (k y hy) (hb.variance_window y hy))
    ext y
    rcases lt_trichotomy 0 y with hy|hy|hy
    · exact hp y hy
    · subst y; simp [variance]
    · simpa only [var_even] using hp (-y) (neg_pos.mpr hy)
  have ca := ha.coeff_variance t ht
  rw [he] at ca
  have hs := uniq ca (hb.coeff_variance t ht)
  rw [mul_right_inj' (by norm_num), Complex.ofReal_inj, power, power, div_pow, div_pow,
    div_left_inj' (pow_ne_zero _ ht)] at hs
  simpa [Real.sqrt_sq_eq_abs] using congrArg Real.sqrt hs

private theorem anti (t : ℝ) (ht : t ≠ 0) : ∃ h : ℝ, 0 < h ∧ wave t h = -1 := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  rcases ht.lt_or_gt with ht|ht
  · refine ⟨Real.pi / (-t), div_pos Real.pi_pos (neg_pos.mpr ht), ?_⟩
    rw [wave, ← Complex.exp_neg_pi_mul_I, Complex.ofReal_div, Complex.ofReal_neg]
    congr 1
    field_simp
  · refine ⟨Real.pi / t, div_pos Real.pi_pos ht, ?_⟩
    rw [wave, ← Complex.exp_pi_mul_I, Complex.ofReal_div]
    congr 1
    field_simp

/-- The signed coefficients determine noncentral critical-line marks. -/
public theorem from_window (ha : Statistics A m) (hb : Statistics B n)
    (k : ∀ h t : ℝ, 0 < h → t ≠ 0 →
      ∃ c, Coefficient (window A h) t c ∧ Coefficient (window B h) t c)
    (t : ℝ) (ht : t ≠ 0) :
    m (t * Complex.I) = n (t * Complex.I) := by
  obtain ⟨h,hh,hw⟩ := anti t ht
  obtain ⟨c,hc,hc'⟩ := k h t hh ht
  have he := (uniq (ha.coeff_window h t hh ht) hc).trans (uniq hc' (hb.coeff_window h t hh ht))
  rw [hw, mul_right_inj' (by norm_num), amplitude, amplitude,
    div_left_inj' (by simpa using ht), Complex.ofReal_inj] at he
  exact he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window
