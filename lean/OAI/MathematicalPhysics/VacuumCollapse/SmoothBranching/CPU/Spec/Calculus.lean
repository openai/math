module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Defs
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion

/-! # Calculus of spectra on the line (Cm2.2, Cn2) -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec

set_option autoImplicit false

public section

noncomputable section

open MeasureTheory
open scoped ContDiff ComplexConjugate FourierTransform
open Micro (cis)

variable {f g : Spec1}

/-! ## Rapid decay -/

theorem integrable_weight : Integrable (fun q : ℝ => ((1+|q|)^2)⁻¹) := by
  convert integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by norm_num) using 2 with q
  rw [Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_two]

theorem integrable_of_decay (hm : Measurable f) (hd : ∃ C, ∀ q, ‖f q‖ * (1+|q|)^2 ≤ C) :
    Integrable f := by
  obtain ⟨C, hC⟩ := hd
  refine (integrable_weight.const_mul C).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => ?_)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact hC q

namespace Rapid

theorem integrable (hf : Rapid f) : Integrable f :=
  integrable_of_decay hf.meas (hf.decay 2)

theorem zero : Rapid (0 : Spec1) :=
  ⟨measurable_const, fun _ => ⟨0, by simp⟩⟩

theorem add (hf : Rapid f) (hg : Rapid g) : Rapid (f+g) := by
  refine ⟨hf.meas.add hg.meas, fun n => ?_⟩
  obtain ⟨C, hC⟩ := hf.decay n
  obtain ⟨D, hD⟩ := hg.decay n
  refine ⟨C+D, fun q => ?_⟩
  simp only [Pi.add_apply]
  exact (mul_le_mul_of_nonneg_right (norm_add_le ..) (by positivity)).trans
    (by rw [add_mul]; exact add_le_add (hC q) (hD q))

theorem mono (hf : Rapid f) (mg : Measurable g) (k : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ q, ‖g q‖ ≤ C * ‖f q‖ * (1+|q|)^k) : Rapid g := by
  refine ⟨mg, fun n => ?_⟩
  obtain ⟨D, hD⟩ := hf.decay (k+n)
  refine ⟨C*D, fun q =>
    (mul_le_mul_of_nonneg_right (h q) (by positivity)).trans ?_⟩
  rw [mul_assoc, ← pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hD q) hC

theorem smul (hf : Rapid f) (c : ℂ) : Rapid (c • f) :=
  hf.mono (hf.meas.const_mul c) 0 (norm_nonneg c) (by simp)

theorem neg (hf : Rapid f) : Rapid (-f) := by simpa using hf.smul (-1)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Spec1} (hf : ∀ i ∈ s, Rapid (f i)) :
    Rapid (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero hf

theorem weight (hf : Rapid f) (n : ℕ) : Rapid (fun q => (q : ℂ)^n * f q) := by
  refine hf.mono (Measurable.mul (by fun_prop) hf.meas) n zero_le_one ?_
  intro q
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, one_mul]
  rw [mul_comm]
  gcongr
  exact le_add_of_nonneg_left zero_le_one

theorem compact (cf : Continuous f) (sf : HasCompactSupport f) : Rapid f := by
  refine ⟨cf.measurable, fun n => ?_⟩
  obtain ⟨C, hC⟩ := (sf.norm.mul_right (f' := fun q => (1+|q|)^n)).exists_bound_of_continuous
    (cf.norm.mul (by fun_prop))
  exact ⟨C, fun q => (le_abs_self _).trans (hC q)⟩

theorem bounded (hf : Rapid f) : ∃ C, ∀ q, ‖f q‖ ≤ C := by
  simpa using hf.decay 0

theorem mul (hf : Rapid f) (hg : Rapid g) : Rapid (f*g) := by
  obtain ⟨C,hC⟩ := hf.bounded
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine hg.mono (hf.meas.mul hg.meas) 0 h0 ?_
  intro q
  simpa using mul_le_mul_of_nonneg_right (hC q) (norm_nonneg (g q))

end Rapid

/-! ## Fourier analysis
We use synthesis even for negative h; this gives both directions with the
same formulas. -/

theorem syn_apply (h : ℝ) (hf : Integrable f) (u : ℝ) :
    syn h f u = ∫ q, cis (q*u/h) * f q := by
  unfold syn
  refine Micro.hintegral_eq volume (x := fun q => cis (q*u/h) * f q)
    (hf.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by unfold cis; fun_prop)) ?_)
  simp [cis, Complex.norm_exp]

theorem proj_eq (h : ℝ) (f : Spec1) :
    proj h f = (2 * (Real.pi : ℂ) * h)⁻¹ • syn (-h) f := by
  unfold proj syn
  ext
  simp only [LinearMap.coe_mk, AddHom.coe_mk, div_neg, Pi.smul_apply, smul_eq_mul]
  simp only [mul_comm]

theorem proj_apply (h : ℝ) (hf : Integrable f) (q : ℝ) :
    proj h f q = (2 * (Real.pi : ℂ) * h)⁻¹ * ∫ u, cis (-(q*u/h)) * f u := by
  rw [proj_eq, Pi.smul_apply, smul_eq_mul, syn_apply _ hf]
  simp only [mul_comm q, div_neg]

private theorem syn_eq (h : ℝ) (hf : Integrable f) (u : ℝ) :
    syn h f u = 𝓕 f ((-1/(2*Real.pi*h)) * u) := by
  rw [syn_apply _ hf, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  dsimp only
  rw [smul_eq_mul, cis, mul_comm Complex.I, Real.inner_apply,
    show (-2)*Real.pi*(q * (-1/(2*Real.pi*h)*u)) = q*u/h by
      by_cases hh : h = 0
      · simp [hh]
      field_simp]

variable {h : ℝ}

private theorem inversion (hh : h ≠ 0) (cf : Continuous f) (hf : Integrable f)
    (hs : Integrable (syn h f)) :
    syn (-h) (syn h f) = (2 * (Real.pi : ℂ) * (|h| : ℝ)) • f := by
  let c := -1/(2*Real.pi*h)
  have hc : c ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero (by positivity) hh)
  have hf' : Integrable (𝓕 f) := by
    rw [← integrable_comp_mul_left_iff _ hc, ← funext (syn_eq h hf)]
    exact hs
  funext u
  let g (q : ℝ) := Complex.exp (↑(2*Real.pi* inner ℝ q u) * Complex.I) • 𝓕 f q
  have hg : ∫ q, g q = f u := by
    rw [← show 𝓕⁻ (𝓕 f) u = _ from Real.fourierInv_eq' _ _, cf.fourierInv_fourier_eq hf hf']
  calc
    _ = ∫ q, g (c*q) := by
      rw [syn_apply _ hs]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      dsimp only [g]
      rw [syn_eq _ hf, cis, mul_comm Complex.I, Real.inner_apply,
        show 2*Real.pi*(c*q*u) = q*u/(-h) by unfold c; field_simp]
      rfl
    _ = _ := by
      rw [Measure.integral_comp_mul_left, hg]
      have : |c⁻¹| = 2*Real.pi*|h| := by simp [c, abs_div, abs_mul, abs_of_pos Real.pi_pos]
      rw [this, Complex.real_smul, Pi.smul_apply, smul_eq_mul]
      simp

theorem proj_syn (hh : 0 < h) (cf : Continuous f) (hf : Integrable f)
    (hs : Integrable (syn h f)) : proj h (syn h f) = f := by
  rw [proj_eq, inversion hh.ne' cf hf hs, abs_of_pos hh, inv_smul_smul₀]
  exact_mod_cast ne_of_gt (show 0 < 2*Real.pi*h by positivity)

theorem syn_proj (hh : 0 < h) (cf : Continuous f) (hf : Integrable f)
    (hp : Integrable (proj h f)) : syn h (proj h f) = f := by
  have hne : 2*(Real.pi : ℂ)*h ≠ 0 := by
    exact_mod_cast ne_of_gt (show 0 < 2*Real.pi*h by positivity)
  rw [proj_eq] at hp ⊢
  have hp' : Integrable (syn (-h) f) := by
    simpa only [smul_inv_smul₀ hne] using hp.smul (2*(Real.pi : ℂ)*h)
  have he := inversion (neg_ne_zero.mpr hh.ne') cf hf hp'
  rw [neg_neg, abs_neg, abs_of_pos hh] at he
  rw [map_smul, he, inv_smul_smul₀ hne]

/-- Integration by parts at arbitrary order. -/
theorem syn_iteratedDeriv {N : ℕ∞} (hf : ContDiff ℝ (N : ℕ∞ω) f)
    (hi : ∀ n : ℕ, n ≤ N → Integrable (iteratedDeriv n f))
    {n : ℕ} (hn : n ≤ N) (h u : ℝ) :
    syn h (iteratedDeriv n f) u = (-Complex.I*u/h)^n * syn h f u := by
  have h0 : Integrable f := by simpa using hi 0 (by simp)
  rw [syn_eq _ (hi _ hn), syn_eq _ h0, Real.fourier_iteratedDeriv hf hi hn]
  simp only [smul_eq_mul]
  suffices 2*(Real.pi : ℂ)*Complex.I*↑((-1/(2*Real.pi*h))*u : ℝ) = -Complex.I*u/h by rw [this]
  by_cases hh : h = 0
  · simp [hh]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hz : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  field_simp

section diff
variable {N : ℕ∞} (hf : ∀ n : ℕ, n ≤ N → Integrable (fun q : ℝ => (q : ℂ)^n * f q))
include hf

private theorem integrable_zero_aux : Integrable f := by simpa using hf 0 (by simp)

private theorem contDiff_ft : ContDiff ℝ (N : ℕ∞ω) (𝓕 f) := by
  apply Real.contDiff_fourier
  intro n hn
  simpa using (hf _ hn).norm

theorem contDiff_syn (h : ℝ) : ContDiff ℝ (N : ℕ∞ω) (syn h f) := by
  rw [funext (syn_eq h (integrable_zero_aux hf))]
  exact (contDiff_ft hf).comp (contDiff_const.mul contDiff_id)

theorem iteratedDeriv_syn (h : ℝ) {n : ℕ} (hn : n ≤ N) :
    iteratedDeriv n (syn h f) =
      (Complex.I/h)^n • syn h (fun q => (q : ℂ)^n * f q) := by
  rw [funext (syn_eq h (integrable_zero_aux hf)),
    iteratedDeriv_comp_const_smul ((contDiff_ft hf).of_le (by exact_mod_cast hn)),
    Real.iteratedDeriv_fourier (N := N) _ hn]
  · let c : ℂ := -2*Real.pi*Complex.I
    let g (x : ℝ) := (x : ℂ)^n * f x
    have e : (fun x : ℝ => (c * (x : ℂ))^n • f x) = c^n • g := by
      funext x
      simp only [g, Pi.smul_apply, smul_eq_mul, mul_pow, mul_assoc]
    rw [e]
    funext u
    rw [← syn_eq _ ((hf _ hn).smul (c^n)), map_smul, Pi.smul_apply, Pi.smul_apply,
      ← Complex.coe_smul, smul_smul, Complex.ofReal_pow, ← mul_pow]
    suffices (↑(-1/(2*Real.pi*h) : ℝ) : ℂ)*c = Complex.I/h by rw [this]
    push_cast
    unfold c
    by_cases hh : h = 0
    · simp [hh]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have hz : (h : ℂ) ≠ 0 := by exact_mod_cast hh
    field_simp
  · intro k hk
    simpa only [Complex.real_smul, Complex.ofReal_pow] using hf _ hk

theorem contDiff_proj (h : ℝ) : ContDiff ℝ (N : ℕ∞ω) (proj h f) := by
  rw [proj_eq]
  exact contDiff_const.smul (contDiff_syn hf _)

theorem iteratedDeriv_proj (h : ℝ) {n : ℕ} (hn : n ≤ N) :
    iteratedDeriv n (proj h f) =
      (-Complex.I/h)^n • proj h (fun q => (q : ℂ)^n * f q) := by
  rw [proj_eq, proj_eq]
  funext x
  rw [iteratedDeriv_const_smul ((contDiff_syn hf _).of_le (by exact_mod_cast hn)).contDiffAt,
    iteratedDeriv_syn hf _ hn, Complex.ofReal_neg, div_neg, neg_div]
  simp only [Pi.smul_apply]
  rw [smul_comm]
end diff

theorem norm_syn_le (hf : Integrable f) (h u : ℝ) :
    ‖syn h f u‖ ≤ ∫ q, ‖f q‖ := by
  rw [syn_apply _ hf]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp [cis, Complex.norm_exp]

theorem Rapid.syn_smooth (hf : Rapid f) (h : ℝ) :
    ContDiff ℝ ∞ (syn h f) :=
  contDiff_syn (fun n _ => (hf.weight n).integrable) _

theorem continuous_syn (hf : Integrable f) (h : ℝ) : Continuous (syn h f) := by
  apply (contDiff_syn (N := 0) _ _).continuous
  intro n hn
  simp at hn
  simpa [hn]

theorem rapid_syn (hh : h ≠ 0) (hf : ContDiff ℝ ∞ f)
    (hi : ∀ n, Integrable (iteratedDeriv n f)) : Rapid (syn h f) := by
  have hf0 : Integrable f := by simpa using hi 0
  refine ⟨(continuous_syn hf0 _).measurable, fun n => ?_⟩
  let A := ∫ q, ‖f q‖
  let B := (∫ q, ‖iteratedDeriv n f q‖) * |h|^n
  refine ⟨max A B * 2^n, fun u => ?_⟩
  by_cases hu : |u| ≤ 1
  · exact mul_le_mul ((norm_syn_le hf0 ..).trans (le_max_left A B))
      (pow_le_pow_left₀ (by positivity) (by linarith only [hu]) _) (by positivity)
      ((norm_nonneg _).trans ((norm_syn_le hf0 h u).trans (le_max_left A B)))
  · have he := norm_syn_le (hi n) h u
    rw [syn_iteratedDeriv hf (fun n _ => hi n) le_top] at he
    simp only [norm_mul, norm_pow, norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, one_mul, div_pow] at he
    rw [mul_comm, ← mul_div_assoc, div_le_iff₀ (pow_pos (abs_pos.mpr hh) n)] at he
    calc
      _ ≤ ‖syn h f u‖ * (|u| * 2)^n := by gcongr; linarith only [hu]
      _ ≤ _ := by
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (he.trans (le_max_right A B)) (by positivity)

theorem rapid_proj (hh : h ≠ 0) (hf : ContDiff ℝ ∞ f)
    (hi : ∀ n, Integrable (iteratedDeriv n f)) : Rapid (proj h f) := by
  rw [proj_eq]
  exact (rapid_syn (neg_ne_zero.mpr hh) hf hi).smul _

theorem compact_iteratedDeriv (hf : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n f) := by
  induction n with
  | zero => simpa
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem rapid_proj_compact (hh : h ≠ 0) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : Rapid (proj h f) :=
  rapid_proj hh hf fun n =>
    (hf.continuous_iteratedDeriv n (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).integrable_of_hasCompactSupport (compact_iteratedDeriv hc n)

theorem syn_proj_compact (hh : 0 < h) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : syn h (proj h f) = f :=
  syn_proj hh hf.continuous (hf.continuous.integrable_of_hasCompactSupport hc)
    (rapid_proj_compact hh.ne' hf hc).integrable

/-! ## Convolution -/

theorem syn_mul_syn (h : ℝ) (hf : Integrable f) (hg : Integrable g) :
    syn h (f * syn (-h) g) = spread (syn h f) g := by
  have hi : Integrable (f * syn (-h) g) :=
    hf.mul_bdd (continuous_syn hg _).aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_syn_le hg _))
  funext u
  rw [syn_apply _ hi, spread]
  calc
    _ = ∫ q, ∫ x, cis (q*(u-x)/h) * (f q * g x) := by
      simp_rw [Pi.mul_apply, syn_apply _ hg, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => integral_congr_ae ?_)
      refine Filter.Eventually.of_forall fun x => ?_
      dsimp only [cis]
      rw [show q*(u-x)/h=q*u/h+x*q/(-h) by ring,
        Complex.ofReal_add, mul_add, Complex.exp_add]
      ring
    _ = _ := by
      rw [integral_integral_swap]
      · simp_rw [← mul_assoc, integral_mul_const, syn_apply _ hf]
      · exact (hf.mul_prod hg).bdd_mul (c := 1)
          (Continuous.aestronglyMeasurable (by unfold cis; fun_prop))
          (by simp [cis, Complex.norm_exp])

theorem proj_scale (hf : Integrable f) {H : ℝ} (hH : 0 < H) (hh : 0 < h) :
    proj h (fun u => f (u/H)) = widen (h/H) (proj 1 f) := by
  funext q
  rw [proj_apply _ (hf.comp_div hH.ne'), widen, proj_apply _ hf, ← mul_assoc]
  let g := fun u => cis (-(q/(h/H)*u/1)) * f u
  have e : (fun u => cis (-(q*u/h)) * f (u/H)) = fun u => g (u/H) := by
    funext u
    dsimp only [g]
    rw [show q/(h/H)*(u/H)/1 = q*u/h by field_simp]
  rw [e, Measure.integral_comp_div, Complex.real_smul, abs_of_pos hH, ← mul_assoc]
  congr 1
  push_cast
  field_simp

theorem spread_smul_left (c : ℂ) (f g : Spec1) :
    spread (c • f) g = c • spread f g := by
  funext q; simp [spread, mul_assoc, integral_const_mul]

theorem proj_mul_syn (h : ℝ) (hf : Integrable f) (hg : Integrable g) :
    proj h (f * syn h g) = spread (proj h f) g := by
  rw [proj_eq, proj_eq, spread_smul_left, ← syn_mul_syn _ hf hg, neg_neg]

theorem mask_spread {m : Spec1} (hm : Integrable m) (hf : Integrable f)
    (hh : 0 < h) {H : ℝ} (hH : 0 < H) :
    mask h H m f = spread (widen (h/H) (proj 1 m)) f := by
  rw [mask_apply, proj_mul_syn _ (hm.comp_div hH.ne') hf, proj_scale hm hH hh]

/-! ## Pulse calculus -/

variable {L L' : ℝ}

theorem compact_of_supp (h : ∀ u, L < |u| → f u = 0) :
    HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 L)
    (fun u hu => Metric.mem_closedBall.mpr (by
      rw [dist_zero_right, Real.norm_eq_abs]; exact le_of_not_gt (fun t => hu (h _ t))))

namespace Pulse

theorem zero : Pulse h L 0 := ⟨0, contDiff_const, fun _ _ => rfl, map_zero _⟩

theorem mono (hf : Pulse h L f) (hl : L ≤ L') : Pulse h L' f := by
  obtain ⟨a, ha, k, rfl⟩ := hf
  exact ⟨a, ha, fun u hu => k _ (hl.trans_lt hu), rfl⟩

theorem add (hf : Pulse h L f) (hg : Pulse h L g) : Pulse h L (f+g) := by
  obtain ⟨a, ha, k, rfl⟩ := hf
  obtain ⟨b, hb, j, rfl⟩ := hg
  exact ⟨a+b, ha.add hb, fun u hu => by simp [k _ hu, j _ hu], map_add _ _ _⟩

theorem smul (hf : Pulse h L f) (c : ℂ) : Pulse h L (c • f) := by
  obtain ⟨a, ha, k, rfl⟩ := hf
  exact ⟨c • a, contDiff_const.smul ha, fun u hu => by simp [k _ hu], map_smul _ _ _⟩

theorem smooth (hf : Pulse h L f) : ContDiff ℝ ∞ f := by
  obtain ⟨a, ha, k, rfl⟩ := hf
  exact contDiff_proj
    (fun n _ => ((Rapid.compact ha.continuous (compact_of_supp k)).weight n).integrable) _

variable (hh : 0 < h)
include hh

theorem rapid (hf : Pulse h L f) : Rapid f := by
  obtain ⟨a, ha, k, rfl⟩ := hf
  exact rapid_proj_compact hh.ne' ha (compact_of_supp k)

theorem supp (hf : Pulse h L f) : ∀ u, L < |u| → syn h f u = 0 := by
  obtain ⟨a, ha, k, rfl⟩ := hf
  rw [syn_proj_compact hh ha (compact_of_supp k)]
  exact k

theorem compact (hf : Pulse h L f) : HasCompactSupport (syn h f) :=
  compact_of_supp (hf.supp hh)

theorem of_syn (cf : Continuous f) (hf : Integrable f)
    (cs : ContDiff ℝ ∞ (syn h f)) (supp : ∀ u, L < |u| → syn h f u = 0) :
    Pulse h L f :=
  ⟨_, cs, supp, proj_syn hh cf hf
    (cs.continuous.integrable_of_hasCompactSupport (compact_of_supp supp))⟩

theorem restore (hf : Pulse h L f) : proj h (syn h f) = f := by
  obtain ⟨a, ha, k, rfl⟩ := hf
  rw [syn_proj_compact hh ha (compact_of_supp k)]

theorem mul (hf : Pulse h L f) (hg : Pulse h L' g) : Pulse h (L+L') (f*g) := by
  have r := (hf.rapid hh).mul (hg.rapid hh)
  refine of_syn hh (hf.smooth.continuous.mul hg.smooth.continuous) r.integrable
    (r.syn_smooth _) (fun u hu => ?_)
  rw [← hg.restore hh, proj_eq, mul_smul_comm, map_smul,
    syn_mul_syn _ (hf.rapid hh).integrable
      (((hg.rapid hh).syn_smooth _).continuous.integrable_of_hasCompactSupport (hg.compact hh))]
  suffices spread (syn h f) (syn h g) u = 0 by simp [this]
  have e : ∀ v, syn h f (u-v) * syn h g v = 0 := by
    intro v
    by_cases hv : L' < |v|
    · rw [hg.supp hh v hv, mul_zero]
    · have e : |u| ≤ |u-v|+|v| := by simpa using abs_add_le (u-v) v
      rw [hf.supp hh _ (by linarith only [e,hu,hv]), zero_mul]
  simp [spread,e]

end Pulse

variable {d : ℝ}

theorem integrable_warp (hf : Integrable f) (h : ℝ) (hd : 0 < 1+d) (ξ : ℝ) :
    Integrable (warp h d ξ f) := by
  rw [funext (warp_apply h d ξ f)]
  exact (hf.comp_div hd.ne').bdd_mul (c := ‖(↑(1+d : ℝ) : ℂ)⁻¹‖)
    (Continuous.aestronglyMeasurable (by unfold cis; fun_prop))
    (by
      have norm_cis (t : ℝ) : ‖cis t‖ = 1 := by simp [cis, Complex.norm_exp]
      simp [norm_cis])

theorem syn_warp (hf : Integrable f) (h : ℝ) (hd : 0 < 1+d) (ξ u : ℝ) :
    syn h (warp h d ξ f) u = syn h f ((1+d)*u + ξ) := by
  rw [syn_apply _ (integrable_warp hf h hd ξ), syn_apply _ hf]
  let g := fun q => cis (q*((1+d)*u + ξ)/h) * f q
  calc
    _ = (↑(1+d : ℝ) : ℂ)⁻¹ * ∫ q, g (q/(1+d)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      dsimp only [g]
      have e : q/(1+d)*((1+d)*u + ξ)/h = q*u/h + q/(1+d)*ξ/h := by
        rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ hd.ne', add_div]
      rw [warp_apply, e]
      unfold cis
      rw [Complex.ofReal_add (q*u/h), mul_add, Complex.exp_add]
      ring
    _ = _ := by
      rw [Measure.integral_comp_div, abs_of_pos hd, Complex.real_smul, inv_mul_cancel_left₀]
      exact_mod_cast hd.ne'

theorem Pulse.alter (hf : Pulse h L f) (hh : 0 < h) (hd : 0 < 1+d) (ξ : ℝ) :
    Pulse h ((L+|ξ|)/(1+d)) (warp h d ξ f) := by
  refine Pulse.of_syn hh ?_ (integrable_warp (hf.rapid hh).integrable _ hd _) ?_ ?_
  · rw [funext (warp_apply h d ξ f)]
    exact (by unfold cis; fun_prop : Continuous (fun q =>
      (↑(1+d : ℝ) : ℂ)⁻¹ * cis (q/(1+d)*ξ/h))).mul
      (hf.smooth.continuous.comp (by fun_prop))
  · rw [funext (syn_warp (hf.rapid hh).integrable _ hd _)]
    exact ((hf.rapid hh).syn_smooth _).comp (by fun_prop)
  · intro u hu
    rw [syn_warp (hf.rapid hh).integrable _ hd]
    apply hf.supp hh
    rw [div_lt_iff₀ hd, mul_comm] at hu
    have e : (1+d)*|u| ≤ |(1+d)*u+ξ|+|ξ| := by
      have := abs_add_le ((1+d)*u+ξ) (-ξ)
      rwa [add_neg_cancel_right, abs_mul, abs_of_pos hd, abs_neg] at this
    exact lt_of_add_lt_add_right (hu.trans_le e)

theorem syn_star (h : ℝ) (f : Spec1) (u : ℝ) :
    syn h (star f) u = conj (syn h f (-u)) := by
  unfold syn
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Complex.star_def, ← Micro.hintegral_star, star_mul']
  congr 2
  funext q
  simp [cis, ← Complex.exp_conj, neg_div]

theorem Rapid.conjugate (hf : Rapid f) : Rapid (star f) := by
  refine hf.mono (continuous_star.measurable.comp hf.meas) 0 zero_le_one ?_
  simp

theorem Pulse.conjugate (hf : Pulse h L f) (hh : 0 < h) :
    Pulse h L (star f) := by
  have r := (hf.rapid hh).conjugate
  refine Pulse.of_syn hh hf.smooth.continuous.star r.integrable (r.syn_smooth _)
    (fun u hu => ?_)
  rw [syn_star, hf.supp hh (-u) (by simpa), map_zero]

theorem syn_rescale (f : Spec1) {h h' : ℝ} (hh : h ≠ 0) (u : ℝ) :
    syn h' f u = syn h f (u*(h/h')) := by
  unfold syn
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have e (q : ℝ) : q*(u*(h/h'))/h = q*u/h' := by
    by_cases hh' : h' = 0
    · simp [hh']
    field_simp
  simp only [e]

theorem Pulse.rescale (hf : Pulse h L f) (hh : 0 < h) {h' : ℝ} (hh' : 0 < h') :
    Pulse h' (L * (h'/h)) f := by
  have r := hf.rapid hh
  refine Pulse.of_syn hh' hf.smooth.continuous r.integrable (r.syn_smooth _)
    (fun u hu => ?_)
  rw [syn_rescale _ hh.ne']
  apply hf.supp hh
  rw [abs_mul, abs_of_pos (div_pos hh hh'), ← div_lt_iff₀ (div_pos hh hh'), div_eq_mul_inv,
    inv_div]
  exact hu

theorem Pulse.masked (hf : Pulse h L f) (hh : 0 < h)
    {m : Spec1} (hm : ContDiff ℝ ∞ m) (H : ℝ) :
    Pulse h L (mask h H m f) := by
  refine ⟨_, ?_, ?_, (mask_apply ..).symm⟩
  · exact (hm.comp (by fun_prop)).mul ((hf.rapid hh).syn_smooth _)
  · intro u hu
    simp [hf.supp hh u hu]

theorem Pulse.syn_mask (hf : Pulse h L f) (hh : 0 < h)
    {m : Spec1} (hm : ContDiff ℝ ∞ m) (H : ℝ) :
    syn h (mask h H m f) = (fun u => m (u/H)) * syn h f := by
  rw [mask_apply]
  exact syn_proj_compact hh
    ((hm.comp (by fun_prop)).mul ((hf.rapid hh).syn_smooth _)) (hf.compact hh).mul_left

@[expose] def arg : Spec1 := fun q => q

theorem deriv_syn (hf : Rapid f) (h : ℝ) :
    deriv (syn h f) = (Complex.I/h) • syn h (arg * f) := by
  simpa [arg, Pi.mul_def] using
    iteratedDeriv_syn (N := ⊤) (fun n _ => (hf.weight n).integrable) h (n := 1) le_top

theorem deriv_proj (hf : Rapid f) (h : ℝ) :
    deriv (proj h f) = (-Complex.I/h) • proj h (arg * f) := by
  simpa [arg, Pi.mul_def] using
    iteratedDeriv_proj (N := ⊤) (fun n _ => (hf.weight n).integrable) h (n := 1) le_top

theorem syn_arg_mul (hf : Rapid f) (hh : h ≠ 0) :
    syn h (arg * f) = (h/Complex.I) • deriv (syn h f) := by
  rw [deriv_syn hf, ← inv_div, inv_smul_smul₀]
  simp [hh]

theorem Pulse.arg_mul (hf : Pulse h L f) (hh : 0 < h) :
    Pulse h L (arg * f) := by
  have r : Rapid (arg * f) := by simpa [arg, Pi.mul_def] using (hf.rapid hh).weight 1
  refine Pulse.of_syn hh
    (Complex.continuous_ofReal.mul hf.smooth.continuous) r.integrable (r.syn_smooth _)
    (fun u hu => ?_)
  have e : syn h f =ᶠ[nhds u] 0 :=
    (continuous_abs.continuousAt.eventually (lt_mem_nhds hu)).mono (fun _ => hf.supp hh _)
  rw [syn_arg_mul (hf.rapid hh) hh.ne', Pi.smul_apply, e.deriv_eq]
  simp

theorem Pulse.deriv_eq (hf : Pulse h L f) (hh : 0 < h) :
    deriv f = (-Complex.I/h) • mask h 1 arg f := by
  rw [mask_apply, show (fun u => arg (u/1)) = arg by simp]
  have r := Rapid.compact ((hf.rapid hh).syn_smooth _).continuous (hf.compact hh)
  rw [← deriv_proj r, hf.restore hh]

theorem Pulse.derivative (hf : Pulse h L f) (hh : 0 < h) :
    Pulse h L (deriv f) := by
  rw [hf.deriv_eq hh]
  exact (hf.masked hh Complex.ofRealCLM.contDiff _).smul _

theorem Pulse.sum {ι : Type*} {s : Finset ι} {f : ι → Spec1}
    (hf : ∀ i ∈ s, Pulse h L (f i)) :
    Pulse h L (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => Pulse.add) Pulse.zero hf

/-! ## Lift cutoff -/

theorem win_smooth : ContDiff ℝ ∞ win :=
  Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem win_zero {u : ℝ} (hu : 2 ≤ |u|) : win u = 0 := by
  rw [win, Real.smoothTransition.zero_of_nonpos, Complex.ofReal_zero]
  rw [← sq_abs]
  nlinarith only [hu]

theorem win_one {u : ℝ} (hu : |u| ≤ 1) : win u = 1 := by
  rw [win, Real.smoothTransition.one_of_one_le, Complex.ofReal_one]
  rw [← sq_abs]
  nlinarith only [hu, abs_nonneg u]

theorem moment_smooth (n : ℕ) : ContDiff ℝ ∞ (moment n) :=
  (Complex.ofRealCLM.contDiff.pow n).mul win_smooth

theorem moment_zero {u : ℝ} (hu : 2 ≤ |u|) (n : ℕ) : moment n u = 0 := by simp [moment, win_zero hu]

theorem moment_base : moment 0 = win := by funext; simp [moment]

theorem moment_compact (n : ℕ) : HasCompactSupport (moment n) :=
  compact_of_supp (fun _ hu => moment_zero hu.le n)

theorem Rapid.pulse_moment (hf : Rapid f) (h : ℝ) {H : ℝ} (hH : 0 < H) (n : ℕ) :
    Pulse h (2*H) (mask h H (moment n) f) := by
  refine ⟨_, ?_, ?_, (mask_apply ..).symm⟩
  · exact ((moment_smooth n).comp (by fun_prop)).mul (hf.syn_smooth _)
  · intro u hu
    rw [Pi.mul_apply, moment_zero, zero_mul]
    rw [abs_div, abs_of_pos hH, le_div_iff₀ hH]
    exact hu.le

theorem Rapid.syn_moment (hf : Rapid f) (hh : 0 < h) {H : ℝ} (hH : 0 < H) (n : ℕ) :
    syn h (mask h H (moment n) f) = (fun u => moment n (u/H)) * syn h f := by
  rw [mask_apply]
  refine syn_proj_compact hh
    (((moment_smooth n).comp (by fun_prop)).mul (hf.syn_smooth _)) ?_
  refine compact_of_supp (L := 2*H) (fun u hu => ?_)
  rw [Pi.mul_apply, moment_zero, zero_mul]
  rw [abs_div, abs_of_pos hH, le_div_iff₀ hH]
  exact hu.le

theorem Rapid.deriv_moment (hf : Rapid f) (hh : 0 < h) {H : ℝ} (hH : 0 < H) (n : ℕ) :
    deriv (mask h H (moment n) f) =
      (-Complex.I/h * H) • mask h H (moment (n+1)) f := by
  rw [(hf.pulse_moment h hH n).deriv_eq hh, mask_apply _ 1, hf.syn_moment hh hH, mask_apply,
    mul_smul, ← map_smul (proj h) (H : ℂ)]
  congr 2
  funext u
  simp [arg, moment, pow_succ']
  have hz : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  simp only [mul_assoc]
  rw [← mul_assoc (H : ℂ), mul_div_cancel₀ _ hz]

/-! ## Two-chart masks -/

@[expose] def Mask.diff (k : ℕ) (m : Mask) : Mask :=
  (deriv m.1, fun v => -(v : ℂ) * ((k : ℂ) * m.2 v + (v : ℂ) * deriv m.2 v))

namespace Fit
variable {m n : Mask} {k l : ℕ}

theorem zero : Fit k 0 :=
  ⟨contDiff_const, contDiff_const, fun _ _ => by simp⟩

theorem add (hm : Fit k m) (hn : Fit k n) : Fit k (m+n) :=
  ⟨hm.smooth.add hn.smooth, hm.smooth_out.add hn.smooth_out,
    fun v hv => by simp [hm.match_eq v hv, hn.match_eq v hv, mul_add]⟩

theorem smul (hm : Fit k m) (c : ℂ) : Fit k (c • m) :=
  ⟨contDiff_const.smul hm.smooth, contDiff_const.smul hm.smooth_out,
    fun v hv => by simp [hm.match_eq v hv, mul_left_comm]⟩

theorem one : Fit 0 1 :=
  ⟨contDiff_const, contDiff_const, fun _ _ => by simp⟩

theorem mul (hm : Fit k m) (hn : Fit l n) : Fit (k+l) (m*n) := by
  refine ⟨hm.smooth.mul hn.smooth, hm.smooth_out.mul hn.smooth_out, fun v hv => ?_⟩
  simp [hm.match_eq v hv, hn.match_eq v hv, pow_add]
  ring

private theorem mask_smooth (hm : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := by
  apply ContDiff.deriv'
  simpa

theorem diff (hm : Fit k m) : Fit k (Mask.diff k m) := by
  have ht := Complex.ofRealCLM.contDiff (n := ∞)
  refine ⟨mask_smooth hm.smooth,
    ht.neg.mul ((contDiff_const.mul hm.smooth_out).add (ht.mul (mask_smooth hm.smooth_out))),
    fun v hv => ?_⟩
  dsimp [Mask.diff]
  have hr := (((hasDerivAt_inv hv).ofReal_comp.pow k).mul
    (((hm.smooth_out.differentiable (by simp)) (v⁻¹)).hasDerivAt.scomp v (hasDerivAt_inv hv)))
  rw [(hr.congr_of_eventuallyEq (f₁ := m.1) ((eventually_ne_nhds hv).mono (fun _ => hm.match_eq _))).deriv]
  cases k <;> simp [Complex.real_smul, pow_succ] <;> ring

theorem bound (hm : Fit k m) :
    ∃ C, ∀ v, ‖m.1 v‖ * (max 1 |v|)^k ≤ C := by
  have compact : IsCompact (Metric.closedBall (0 : ℝ) 1) := isCompact_closedBall _ _
  obtain ⟨A,hA⟩ := compact.exists_bound_of_continuousOn hm.smooth.continuous.continuousOn
  obtain ⟨B,hB⟩ := compact.exists_bound_of_continuousOn hm.smooth_out.continuous.continuousOn
  refine ⟨max A B, fun v => ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hA hB
  rcases le_total |v| 1 with hv | hv
  · rw [max_eq_left hv, one_pow, mul_one]
    exact le_max_of_le_left (hA _ hv)
  · have h0 : v ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hv)
    rw [max_eq_right hv, hm.match_eq v h0, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_inv, inv_pow, mul_right_comm, inv_mul_cancel₀
        (pow_ne_zero _ (abs_pos.mpr h0).ne'), one_mul]
    exact le_max_of_le_right (hB _ (by rw [abs_inv]; exact inv_le_one_of_one_le₀ hv))

theorem integrable (hm : Fit k m) (hk : 2 ≤ k) : Integrable m.1 := by
  obtain ⟨C,hC⟩ := hm.bound
  refine integrable_of_decay hm.smooth.continuous.measurable ⟨C*2^2, fun v => ?_⟩
  have h : 1 + |v| ≤ max 1 |v| * 2 := by
    rw [mul_two]
    exact add_le_add (le_max_left ..) (le_max_right ..)
  calc
    _ ≤ ‖m.1 v‖ * (max 1 |v| * 2)^2 := by gcongr
    _ ≤ _ := by
      rw [mul_pow, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left ..) hk)
        (norm_nonneg _)).trans (hC v)

theorem integrable_iteratedDeriv (hm : Fit k m) (hk : 2 ≤ k) (n : ℕ) :
    Integrable (iteratedDeriv n m.1) := by
  induction n generalizing m with
  | zero => simpa using hm.integrable hk
  | succ _ ih => rw [iteratedDeriv_succ']; exact (ih hm.diff :)

theorem arg_power (hm : Fit k m) (hl : l ≤ k) : Fit (k-l) (arg^l*m.1, m.2) := by
  refine ⟨(Complex.ofRealCLM.contDiff.pow l).mul hm.smooth, hm.smooth_out, fun v hv => ?_⟩
  dsimp only [arg, Pi.mul_apply, Pi.pow_apply]
  rw [hm.match_eq v hv, pow_sub₀ _ (by exact_mod_cast inv_ne_zero hv) hl, Complex.ofReal_inv]
  rw [inv_pow, inv_pow, inv_inv]
  ring

theorem kernel_rapid (hm : Fit k m) (hk : 2 ≤ k) : Rapid (proj 1 m.1) :=
  rapid_proj one_ne_zero hm.smooth (hm.integrable_iteratedDeriv hk)

theorem kernel_mass (hm : Fit k m) (hk : 2 ≤ k) :
    (∫ q, proj 1 m.1 q) = m.1 0 := by
  have e := congrFun (syn_proj zero_lt_one hm.smooth.continuous (hm.integrable hk)
    ((hm.kernel_rapid hk).integrable)) 0
  rw [syn_apply _ (hm.kernel_rapid hk).integrable] at e
  simpa [cis] using e

end Fit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec
