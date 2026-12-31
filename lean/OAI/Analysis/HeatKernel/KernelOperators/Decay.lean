module

public import OAI.MeasureTheory.Integral.IntegralLpNorm
public import OAI.Analysis.HeatKernel.Gaussian
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import OAI.Analysis.HeatKernel.LebesgueOperators
public import OAI.Analysis.Analytic.BanachSpace.Holo.HolomorphicFamilies
import OAI.Analysis.VectorCalculus.RayIntegrals

/-! # Parabolically scaled kernel estimates

Both kernels satisfy a standard pointwise estimate. Here we collect its
consequences for moments and `L^p` norms.
-/

open OAI.Analysis.Analytic.BanachSpace OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus OAI.MeasureTheory.Integral

namespace OAI.Analysis

@[expose] public noncomputable section

open _root_.MeasureTheory Filter Set
open scoped Topology ContDiff ENNReal Real

namespace HeatKernel.KernelOperators

open RCLike (re)
open scoped FastNormed FastVector FastLp

section Decay

variable {d : ℕ} {E 𝕜 : Type} [NormedAddCommGroup E] [RCLike 𝕜]
variable {A B a b t C n m s : ℝ} {z w : 𝕜} {p : ℝ≥0∞}

/-! ## Sectors -/

theorem sector_mono (h : A ≤ B) : heatSector (𝕜 := 𝕜) A ⊆ heatSector B :=
  fun _ hz => ⟨hz.1, hz.2.trans (mul_le_mul_of_nonneg_right h hz.1)⟩

theorem sector_add (hz : z ∈ heatSector A) (hw : w ∈ heatSector A) :
    z + w ∈ heatSector A := by
  unfold heatSector
  rw [mem_ofPred_eq, map_add, mul_add]
  exact ⟨add_nonneg hz.1 hw.1, (norm_add_le ..).trans (add_le_add hz.2 hw.2)⟩

theorem sector_ofReal (ht : 0 ≤ t) : (t : 𝕜) ∈ heatSector 1 := by
  simp [heatSector, ht, abs_of_nonneg]

theorem sector_smul (ht : 0 ≤ t) (hz : z ∈ heatSector A) :
    t • z ∈ heatSector A := by
  unfold heatSector
  rw [mem_ofPred_eq, RCLike.smul_re, norm_smul,
    Real.norm_of_nonneg ht, mul_left_comm]
  exact ⟨mul_nonneg ht hz.1, mul_le_mul_of_nonneg_left hz.2 ht⟩

theorem sector_re_pos (hz : z ∈ heatSector A) (hz' : z ≠ 0) : 0 < re z := by
  refine hz.1.lt_of_ne fun he => (norm_pos_iff.mpr hz').not_ge ?_
  exact hz.2.trans_eq (by rw [← he, mul_zero])

theorem eventually_sector (hz : 0 < re z) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ᶠ w in 𝓝 z, w ∈ heatSector A := by
  obtain ⟨A, h⟩ := exists_gt (max 1 (‖z‖ / re z))
  rw [max_lt_iff, div_lt_iff₀ hz] at h
  refine ⟨A, h.1.le, ?_⟩
  filter_upwards [eventually_re_pos hz, (isOpen_lt continuous_norm
    (continuous_const.mul RCLike.continuous_re)).mem_nhds h.2] with w hw hw'
  exact ⟨hw.le, le_of_lt hw'⟩

/-! ## Weight functions -/

def weight (n : ℝ) (x : V d) : ℝ := (1 + ‖x‖) ^ (-n)

theorem weight_pos (n : ℝ) (x : V d) : 0 < weight n x := by
  unfold weight
  positivity

theorem continuous_weight (n : ℝ) : Continuous (weight (d := d) n) :=
  (continuous_const.add continuous_norm).rpow_const
    (fun x => .inl (show 1 + ‖x‖ ≠ 0 by positivity))

theorem weight_mono (hab : a ≤ b) (x : V d) : weight b x ≤ weight a x :=
  Real.rpow_le_rpow_of_exponent_le (by simp) (neg_le_neg hab)

theorem weight_le_one (hn : 0 ≤ n) (x : V d) : weight n x ≤ 1 :=
  (weight_mono hn x).trans_eq (by simp [weight])

theorem memLp_weight (hp : d * p.toReal⁻¹ < n) :
    MemLp (weight (d := d) n) p volume := by
  have hm := (continuous_weight (d := d) n).aestronglyMeasurable (μ := volume)
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff_aestronglyMeasurable.mpr hm
  rcases eq_or_ne p ⊤ with rfl | hpt
  · simp only [ENNReal.toReal_top, inv_zero, mul_zero] at hp
    refine memLp_top_of_bound hm 1 (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (weight_pos n x).le]
    exact weight_le_one hp.le x
  rw [mul_inv_lt_iff₀ (ENNReal.toReal_pos hp0 hpt)] at hp
  rw [← integrable_norm_rpow_iff hm hp0 hpt]
  have he (x : V d) : ‖weight n x‖ ^ p.toReal = (1 + ‖x‖) ^ (-(n * p.toReal)) := by
    rw [Real.norm_of_nonneg (weight_pos n x).le, ← neg_mul, Real.rpow_mul (by positivity)]
    rfl
  simp_rw [he]
  exact integrable_one_add_norm (by simpa only [V, finrank_euclideanSpace_fin])

theorem decay_exp (d : ℕ) (hp : 1 ≤ p) : d * p.toReal⁻¹ < d + 1 := by
  have h : p.toReal⁻¹ ≤ 1 := by
    rw [← ENNReal.toReal_inv, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono (by simp) (ENNReal.inv_le_one.mpr hp)
  exact (mul_le_of_le_one_right (by positivity) h).trans_lt (lt_add_one _)

theorem weight_compare (hn : 0 ≤ n) {x y : V d} (hC : 0 < C)
    (h : 1 + ‖y‖ ≤ C * (1 + ‖x‖)) : weight n x ≤ C ^ n * weight n y := by
  have h' := Real.rpow_le_rpow (by positivity) h hn
  rw [Real.mul_rpow hC.le (by positivity)] at h'
  unfold weight
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), mul_comm]
  exact h'

theorem weight_sub (hn : 0 ≤ n) (x y : V d) :
    weight n (x - y) ≤ (1 + ‖x‖) ^ n * weight n y := by
  apply weight_compare hn (by positivity)
  have h : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by simpa using norm_sub_le x (x - y)
  linarith only [h, mul_nonneg (norm_nonneg x) (norm_nonneg (x - y))]

theorem weight_inv_smul (hn : 0 ≤ n) (ha : 0 < a) (x : V d) :
    weight n (a⁻¹ • x) ≤ (1 + a) ^ n * weight n x := by
  apply weight_compare hn (by positivity)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, mul_add a,
    mul_inv_cancel_left₀ ha.ne', one_mul, mul_one]
  linarith only [ha, show 0 ≤ a⁻¹ * ‖x‖ by positivity]

/-! ## Decay -/

/-- One-scale pointwise bound at time `t`. `m` is singular order (e.g., zero
for model Gaussian), `n` the power of spatial decay. -/
structure Envelope (t m n : ℝ) (f : V d → E) (C : ℝ) : Prop where
  pos : 0 < t
  nonneg : 0 ≤ C
  bound (x : V d) :
    ‖f x‖ ≤ C * √t ^ (-(d + m)) * weight n ((√t)⁻¹ • x)

variable {f : V d → E}

theorem Envelope.mono (h : Envelope t m n f C) (hab : b ≤ n) :
    Envelope t m b f C :=
  ⟨h.pos, h.nonneg, fun x => (h.bound x).trans <|
    mul_le_mul_of_nonneg_left (weight_mono hab _) (mul_nonneg h.nonneg (by positivity))⟩

theorem Envelope.bound_weight (h : Envelope t m n f C) (hn : 0 ≤ n) (x : V d) :
    ‖f x‖ ≤ C * √t ^ (-(d + m)) * (1 + √t) ^ n * weight n x := by
  rw [mul_assoc]
  exact (h.bound x).trans (mul_le_mul_of_nonneg_left
    (weight_inv_smul hn (Real.sqrt_pos.mpr h.pos) x) (mul_nonneg h.nonneg (by positivity)))

theorem critical_factor (ht : 0 < t) (x : V d) :
    C * √t ^ (-n) * weight n ((√t)⁻¹ • x) = C / (√t + ‖x‖) ^ n := by
  have hr : √t ≠ 0 := by positivity
  rw [weight, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc,
    ← Real.mul_rpow (by positivity) (by positivity), mul_add, mul_one,
    mul_inv_cancel_left₀ hr, Real.rpow_neg (by positivity), div_eq_mul_inv]

theorem eLpNorm_dilate {a : ℝ} (ha : 0 < a) (hf : Continuous f) (p : ℝ≥0∞) :
    eLpNorm (f ∘ fun x => a⁻¹ • x) p volume =
      ENNReal.ofReal (a ^ (d * p.toReal⁻¹)) * eLpNorm f p volume := by
  rw [← eLpNorm_map_measure (f := fun x => a⁻¹ • x) hf.aestronglyMeasurable
      (continuous_id'.const_smul a⁻¹).aemeasurable,
    Measure.map_addHaar_smul _ (by positivity),
    show Module.finrank ℝ (V d) = d from finrank_euclideanSpace_fin,
    inv_pow, inv_inv, abs_of_pos (by positivity),
    eLpNorm_smul_measure_of_ne_zero (by positivity), smul_eq_mul,
    one_div, ENNReal.toReal_inv, ENNReal.ofReal_rpow_of_nonneg
      (by positivity) (by positivity), Real.rpow_mul ha.le, Real.rpow_natCast]

def decayCost (d : ℕ) (n : ℝ) (p : ℝ≥0∞) : ℝ :=
  1 + (eLpNorm (weight (d := d) n) p volume).toReal

theorem decayCost_pos (d : ℕ) (n : ℝ) (p : ℝ≥0∞) : 0 < decayCost d n p := by
  unfold decayCost
  positivity

theorem Envelope.integralLpNorm_le (h : Envelope t m n f C) (hp : d * p.toReal⁻¹ < n) :
    integralLpNorm f p volume ≤ ENNReal.ofReal
      (C * decayCost d n p * t ^ ((d * p.toReal⁻¹ - d - m) / 2)) := by
  have ht := h.pos
  have hC := h.nonneg
  let g := weight (d := d) n ∘ fun x => (√t)⁻¹ • x
  have hg : Continuous g := (continuous_weight n).comp (by fun_prop)
  refine (OAI.MeasureTheory.Integral.integralLpNorm_le (p := p) (g := (C * √t ^ (-(d + m))) • g)
    (hg.const_smul _).aestronglyMeasurable (fun x => (h.bound x).trans (le_abs_self _))).trans ?_
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg (by positivity),
    eLpNorm_dilate (by positivity) (continuous_weight n),
    ← ENNReal.ofReal_toReal (memLp_weight hp).eLpNorm_ne_top,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : t ^ ((d * p.toReal⁻¹ - d - m) / 2) =
      √t ^ (-(d + m)) * √t ^ (d * p.toReal⁻¹) := by
    rw [← Real.rpow_add (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
    congr 1; ring
  rw [he, ← mul_assoc, mul_assoc C, mul_right_comm C]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC) (by positivity)

theorem Envelope.eLpNorm_le (h : Envelope t m n f C) (hp : d * p.toReal⁻¹ < n)
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm f p volume ≤ ENNReal.ofReal
      (C * decayCost d n p * t ^ ((d * p.toReal⁻¹ - d - m) / 2)) := by
  rw [← integralLpNorm_eq hf]
  exact h.integralLpNorm_le hp

theorem Envelope.memLp (h : Envelope t m n f C) (hp : d * p.toReal⁻¹ < n)
    (hf : Continuous f) : MemLp f p volume :=
  (h.eLpNorm_le hp hf.aestronglyMeasurable).trans_lt ENNReal.ofReal_lt_top

theorem Envelope.moment (h : Envelope t m n f C) (hs : 0 ≤ s) :
    Envelope t (m - s) (n - s) (fun x => ‖x‖ ^ s * ‖f x‖) C := by
  refine ⟨h.pos, h.nonneg, fun x => ?_⟩
  rw [Real.norm_of_nonneg (by positivity)]
  let y := (√t)⁻¹ • x
  have ht := Real.sqrt_pos.mpr h.pos
  have hxy : ‖x‖ ≤ √t * (1 + ‖y‖) := by
    dsimp only [y]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_add,
      mul_inv_cancel_left₀ ht.ne']
    exact le_add_of_nonneg_left (by positivity)
  refine (mul_le_mul (Real.rpow_le_rpow (by positivity) hxy hs) (h.bound x)
    (by positivity) (by positivity)).trans_eq ?_
  unfold weight
  rw [Real.mul_rpow ht.le (by positivity),
    show -(d + (m - s)) = s + -(d + m) by ring,
    show -(n - s) = s + -n by ring,
    Real.rpow_add ht, Real.rpow_add (by positivity : 0 < 1 + ‖y‖)]
  ring

theorem Envelope.integral_moment (h : Envelope t m n f C) (hs : 0 ≤ s)
    (hs' : d + s < n) (hf : Continuous f) :
    Integrable (fun x => ‖x‖ ^ s * ‖f x‖) ∧
    (∫ x, ‖x‖ ^ s * ‖f x‖) ≤ C * decayCost d (n - s) 1 * t ^ ((s - m) / 2) := by
  let g := fun x => ‖x‖ ^ s * ‖f x‖
  have hg : Continuous g :=
    (continuous_norm.rpow_const fun _ => .inr hs).mul hf.norm
  have hp : d * (1 : ℝ≥0∞).toReal⁻¹ < n - s := by simpa [lt_sub_iff_add_lt]
  refine ⟨memLp_one_iff_integrable.mp ((h.moment hs).memLp hp hg), ?_⟩
  refine ((le_abs_self (∫ x, g x)).trans (norm_integral_le_integral_norm g)).trans ?_
  rw [integral_norm_eq_lintegral_enorm hg.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (mul_nonneg h.nonneg (decayCost_pos ..).le) (Real.rpow_nonneg h.pos.le _))
  simpa using (h.moment hs).eLpNorm_le hp hg.aestronglyMeasurable

theorem exp_le_weight (d : ℕ) (n : ℝ) (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧
    ∀ {t : ℝ}, 0 < t → ∀ x : V d, Real.exp (-‖x‖ ^ 2 / (a * t)) ≤
      C * weight n ((√t)⁻¹ • x) := by
  obtain ⟨m, hm⟩ := exists_nat_gt n
  obtain ⟨C, hC, h⟩ := absorb_gaussian m ha
  refine ⟨C, hC, fun {t} ht x => ?_⟩
  let y := (√t)⁻¹ • x
  have he : -‖x‖ ^ 2 / (a * t) = -(‖y‖ ^ 2 / a) := by
    dsimp only [y]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
      Real.sq_sqrt ht.le]
    ring
  rw [he, Real.exp_neg, weight, Real.rpow_neg (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), mul_comm _ C]
  refine (Real.rpow_le_rpow_of_exponent_le (by simp) hm.le).trans ?_
  rw [Real.rpow_natCast]
  exact h ‖y‖ (norm_nonneg _)

theorem envelope_gaussianKernel (is : List (Fin d)) (A n : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {z : 𝕜}, 0 < re z → z ∈ heatSector A →
      Envelope (re z) is.length n (iteratedPartialDeriv is (gaussianKernel z)) C := by
  have ha : 0 < 5 * max 1 A ^ 2 := by positivity
  obtain ⟨B, hB, h⟩ := norm_iteratedPartialDeriv_gaussianKernel_le (𝕜 := 𝕜) is (le_max_left 1 A)
  obtain ⟨D, hD, h'⟩ := exp_le_weight d n ha
  refine ⟨B * D, by positivity, fun {z} hz hz' => ⟨hz, by positivity, fun x => ?_⟩⟩
  refine (h hz (sector_mono (le_max_right ..) hz') x).trans ?_
  refine (mul_le_mul_of_nonneg_left (h' hz x) (by positivity)).trans_eq ?_
  rw [Real.rpow_neg (by positivity), ← Nat.cast_add, Real.rpow_natCast]
  ring

theorem memLp_iteratedPartialDeriv_gaussianKernel (is : List (Fin d)) (hz : 0 < re z) (p : ℝ≥0∞) :
    MemLp (iteratedPartialDeriv is (gaussianKernel z)) p volume := by
  obtain ⟨n, hn⟩ := exists_gt (d * p.toReal⁻¹)
  obtain ⟨A, -, hz'⟩ := eventually_sector hz
  obtain ⟨_, -, h⟩ := envelope_gaussianKernel (𝕜 := 𝕜) is A n
  exact (h hz hz'.self_of_nhds).memLp hn (continuous_iteratedPartialDeriv_of_contDiff
    ((contDiff_gaussianKernel z).of_le (nat_le_infty _)))

theorem integral_norm_iteratedPartialDeriv_gaussianKernel_le
    (is : List (Fin d)) (hs : 0 ≤ s) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {z : 𝕜}, 0 < re z → z ∈ heatSector A →
      Integrable (fun x => ‖x‖ ^ s * ‖iteratedPartialDeriv is (gaussianKernel z) x‖) ∧
      (∫ x, ‖x‖ ^ s * ‖iteratedPartialDeriv is (gaussianKernel z) x‖) ≤
        C * re z ^ ((s - is.length) / 2) := by
  obtain ⟨n, hn⟩ := exists_gt (d + s)
  obtain ⟨B, hB, h⟩ := envelope_gaussianKernel (𝕜 := 𝕜) is A n
  exact ⟨_, mul_pos hB (decayCost_pos ..), fun hz hz' =>
    (h hz hz').integral_moment hs hn (continuous_iteratedPartialDeriv_of_contDiff
      ((contDiff_gaussianKernel _).of_le (nat_le_infty _)))⟩

/-! ## Profiles -/

variable [NormedSpace ℝ E] [NormedSpace 𝕜 E]

/-- Family solving the heat equation with parabolic estimates: both orders
in `Envelope` go up by one per derivative. -/
structure Profile (m n : ℝ) (k : 𝕜 → V d → E) : Prop where
  smooth {z : 𝕜} (hz : 0 < re z) : ContDiff ℝ ∞ (k z)
  deriv_iteratedPartialDeriv (is : List (Fin d)) {z : 𝕜} (hz : 0 < re z) (x : V d) :
    HasDerivAt (fun w => iteratedPartialDeriv is (k w) x)
      (coordLaplacian (iteratedPartialDeriv is (k z)) x) z
  envelope_iteratedPartialDeriv (is : List (Fin d)) (A : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {z}, 0 < re z → z ∈ heatSector A →
      Envelope (re z) (m + is.length) (n + is.length) (iteratedPartialDeriv is (k z)) C

theorem profile_gaussianKernel (d : ℕ) (n : ℝ) : Profile 0 n (gaussianKernel (d := d) (𝕜 := 𝕜)) where
  smooth _ := contDiff_gaussianKernel _
  deriv_iteratedPartialDeriv is _ hz := hasDerivAt_iteratedPartialDeriv_gaussianKernel is hz
  envelope_iteratedPartialDeriv is A := by rw [zero_add]; exact envelope_gaussianKernel is A _

variable {k l : 𝕜 → V d → E}

theorem Profile.mono (h : Profile m n k) (hb : b ≤ n) : Profile m b k where
  smooth := h.smooth
  deriv_iteratedPartialDeriv := h.deriv_iteratedPartialDeriv
  envelope_iteratedPartialDeriv is A := by
    obtain ⟨C, hC, h'⟩ := h.envelope_iteratedPartialDeriv is A
    exact ⟨C, hC, fun hz hs => (h' hz hs).mono (by gcongr)⟩

theorem Profile.diff (h : Profile m n k) (js : List (Fin d)) :
    Profile (m + js.length) (n + js.length) (fun w => iteratedPartialDeriv js (k w)) where
  smooth hz := contDiff_iteratedPartialDeriv (h.smooth hz) js (WithTop.coe_le_coe.mpr le_top)
  deriv_iteratedPartialDeriv is _ hz x :=
    by simpa only [iteratedPartialDeriv_append] using h.deriv_iteratedPartialDeriv (is ++ js) hz x
  envelope_iteratedPartialDeriv is A := by
    simpa only [List.length_append, Nat.cast_add,
      add_comm (is.length : ℝ) (js.length : ℝ), add_assoc, iteratedPartialDeriv_append]
      using h.envelope_iteratedPartialDeriv (is ++ js) A

theorem Profile.deriv (h : Profile m n k) (hz : 0 < re z) (x : V d) :
    HasDerivAt (fun w => k w x) (coordLaplacian (k z) x) z :=
  h.deriv_iteratedPartialDeriv [] hz x

theorem Profile.cd (h : Profile m n k) (hz : 0 < re z) (i : ℕ) {x : V d} :
    ContDiffAt ℝ (i : ℕ∞ω) (k z) x :=
  (h.smooth hz).contDiffAt.of_le (nat_le_infty i)

theorem Profile.envelope (h : Profile m n k) (A : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {z}, 0 < re z → z ∈ heatSector A → Envelope (re z) m n (k z) C := by
  simpa using h.envelope_iteratedPartialDeriv [] A

theorem Profile.congr (h : Profile m n k) (he : ∀ {z}, 0 < re z → k z = l z) :
    Profile m n l where
  smooth hz := he hz ▸ h.smooth hz
  deriv_iteratedPartialDeriv is _ hz x := by
    rw [← he hz]
    refine (h.deriv_iteratedPartialDeriv is hz x).congr_of_eventuallyEq ?_
    filter_upwards [eventually_re_pos hz] with _ hw using by rw [he hw]
  envelope_iteratedPartialDeriv is A := by
    obtain ⟨C, hC, h'⟩ := h.envelope_iteratedPartialDeriv is A
    exact ⟨C, hC, fun hz hs => he hz ▸ h' hz hs⟩

theorem Profile.add (h : Profile m n k) (g : Profile m n l) :
    Profile m n (fun w x => k w x + l w x) := by
  have he (is : List (Fin d)) {z : 𝕜} (hz : 0 < re z) :
      iteratedPartialDeriv is (fun x => k z x + l z x) =
        fun x => iteratedPartialDeriv is (k z) x + iteratedPartialDeriv is (l z) x :=
    funext fun _ => iteratedPartialDeriv_add is (h.cd hz _) (g.cd hz _)
  refine ⟨fun hz => (h.smooth hz).add (g.smooth hz), ?_, ?_⟩
  · intro is z hz x
    rw [he is hz, coordLaplacian_add ((h.diff is).cd hz 2) ((g.diff is).cd hz 2)]
    refine ((h.deriv_iteratedPartialDeriv is hz x).add
      (g.deriv_iteratedPartialDeriv is hz x)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_re_pos hz] with _ hw
    rw [he is hw]
    rfl
  · intro is A
    obtain ⟨B, hB, hb⟩ := h.envelope_iteratedPartialDeriv is A
    obtain ⟨D, hD, hd⟩ := g.envelope_iteratedPartialDeriv is A
    refine ⟨B + D, by positivity, fun hz hs => ?_⟩
    rw [he is hz]
    refine ⟨hz, by positivity, fun x => (norm_add_le ..).trans ?_⟩
    rw [add_mul, add_mul]
    exact add_le_add ((hb hz hs).bound x) ((hd hz hs).bound x)

theorem Profile.clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace 𝕜 F] (h : Profile m n k) (L : E →L[𝕜] F) :
    Profile m n (fun w x => L (k w x)) := by
  have he (is : List (Fin d)) {z : 𝕜} (hz : 0 < re z) :
      iteratedPartialDeriv is (fun x => L (k z x)) = fun x => L (iteratedPartialDeriv is (k z) x) :=
    funext fun _ => iteratedPartialDeriv_clm is L (h.cd hz _)
  refine ⟨fun hz => (L.restrictScalars ℝ).contDiff.comp (h.smooth hz), ?_, ?_⟩
  · intro is z hz x
    rw [he is hz, coordLaplacian_clm L ((h.diff is).cd hz 2)]
    have hd := L.hasFDerivAt.comp_hasDerivAt z (h.deriv_iteratedPartialDeriv is hz x)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [eventually_re_pos hz] with _ hw
    rw [he is hw]
    rfl
  · intro is A
    obtain ⟨B, hB, hb⟩ := h.envelope_iteratedPartialDeriv is A
    refine ⟨(‖L‖ + 1) * B, by positivity, fun hz hs => ?_⟩
    rw [he is hz]
    refine ⟨hz, by positivity, fun x => (L.le_opNorm _).trans ?_⟩
    rw [mul_assoc (‖L‖ + 1), mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
      ((hb hz hs).bound x) (norm_nonneg _) (by positivity)

theorem profile_zero : Profile m n (fun _ : 𝕜 => (0 : V d → E)) where
  smooth _ := contDiff_const
  deriv_iteratedPartialDeriv is z _ x := by
    simp_rw [iteratedPartialDeriv_zero, coordLaplacian_zero]
    exact hasDerivAt_const z 0
  envelope_iteratedPartialDeriv is _ := by
    refine ⟨1, zero_lt_one, fun hz _ => ?_⟩
    rw [iteratedPartialDeriv_zero]
    exact ⟨hz, zero_le_one, fun x => (norm_zero.trans_le <|
      mul_nonneg (by positivity) (weight_pos ..).le)⟩

theorem profile_sum {ι : Type} {f : ι → 𝕜 → V d → E} (s : Finset ι)
    (h : ∀ i, Profile m n (f i)) : Profile m n (fun w x => ∑ i ∈ s, f i w x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp_rw [Finset.sum_empty]; exact profile_zero
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i).add ih

/-- Specialization to sufficiently fast decay for Lᵖ estimates. -/
abbrev IntegrableProfile (m : ℝ) (k : 𝕜 → V d → E) : Prop := Profile m (d + 1) k

theorem Profile.solution_diff (h : IntegrableProfile m k) (is : List (Fin d)) :
    IntegrableProfile (m + is.length) (fun w => iteratedPartialDeriv is (k w)) :=
  (h.diff is).mono (le_add_of_nonneg_right (by positivity))

theorem Profile.memLp (h : IntegrableProfile m k) (hz : 0 < re z) (hp : 1 ≤ p) :
    MemLp (k z) p volume := by
  obtain ⟨A, -, hs⟩ := eventually_sector hz
  obtain ⟨_, -, hb⟩ := h.envelope A
  exact (hb hz hs.self_of_nhds).memLp (decay_exp d hp) (h.smooth hz).continuous

omit [NormedSpace ℝ E] in
theorem eventually_weight_of_envelope {α : Type*} {T : α → ℝ} {g : α → V d → E}
    {l : Filter α} (hn : 0 ≤ n) (ht : 0 < t) (hT : Tendsto T l (𝓝 t))
    (h : ∀ᶠ y in l, Envelope (T y) m n (g y) C) :
    ∃ D : ℝ, ∀ᶠ y in l, ∀ x, ‖g y x‖ ≤ D * weight n x := by
  let u (s : ℝ) := C * √s ^ (-(d + m)) * (1 + √s) ^ n
  have hc : ContinuousAt u t := by
    unfold u
    exact (continuousAt_const.mul
      (continuousAt_id.sqrt.rpow_const (.inl (by simpa using (Real.sqrt_pos.mpr ht).ne')))).mul
      ((continuousAt_const.add continuousAt_id.sqrt).rpow_const (.inr hn))
  obtain ⟨D, hD⟩ := exists_gt (u t)
  refine ⟨D, ?_⟩
  filter_upwards [h, (hc.tendsto.comp hT).eventually (gt_mem_nhds hD)] with y hy hy' x
  exact (hy.bound_weight hn x).trans
    (mul_le_mul_of_nonneg_right (le_of_lt hy') (weight_pos ..).le)

theorem Profile.eventually_weight (h : IntegrableProfile m k) (hz : 0 < re z) :
    ∃ D : ℝ, ∀ᶠ w in 𝓝 z, ∀ x, ‖k w x‖ ≤ D * weight (d + 1) x := by
  obtain ⟨A, -, hs⟩ := eventually_sector hz
  obtain ⟨_, -, hb⟩ := h.envelope A
  exact eventually_weight_of_envelope (by positivity) hz RCLike.continuous_re.continuousAt
    ((eventually_re_pos hz).mp (hs.mono fun _ ha hw => hb hw ha))

end Decay

/-! ## Differentiating kernels in `L^p`

A local domination argument, including for `p = ∞`. We also prove
a criterion for holomorphy from pointwise holomorphy.
-/

open Metric

section General

variable {α E 𝕜 : Type} [MeasurableSpace α] [NormedAddCommGroup E] [RCLike 𝕜]
variable {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : α → ℝ}

theorem norm_lp_le {X : Lp E p μ} (hw : MemLp w p μ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ x ∂μ, ‖X x‖ ≤ c * w x) : ‖X‖ ≤ c * ‖hw.toLp w‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hw.coeFn_toLp, h] with x he hx
  rw [he]
  exact hx.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hc)

private theorem mvt₂ [NormedSpace 𝕜 E] {f g d : 𝕜 → E} {x y : 𝕜} {C r : ℝ}
    (h : ∀ z ∈ ball x r, HasDerivAt f (g z) z ∧ HasDerivAt g (d z) z ∧ ‖d z‖ ≤ C)
    (hy : y ∈ ball x r) :
    ‖f y - f x - (y - x) • g x‖ ≤ ‖y - x‖ ^ 2 * C := by
  let S := closedBall x (dist y x)
  have hs : S ⊆ ball x r := closedBall_subset_ball hy
  have hx : x ∈ S := mem_closedBall_self dist_nonneg
  have hc : Convex ℝ S := convex_closedBall ..
  have hC := (norm_nonneg _).trans (h x (hs hx)).2.2
  have hb (z : 𝕜) (hz : z ∈ S) : ‖g z - g x‖ ≤ C * ‖y - x‖ := by
    refine (hc.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun _ hw => (h _ (hs hw)).2.1.hasDerivWithinAt)
      (fun _ hw => (h _ (hs hw)).2.2) hx hz).trans ?_
    exact mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm, ← dist_eq_norm]) hC
  have hd (z : 𝕜) (hz : z ∈ S) :
      HasDerivAt (fun w => f w - w • g x) (g z - g x) z :=
    (h _ (hs hz)).1.fun_sub (hasDerivAt_smul ..)
  rw [sub_smul, sub_sub_sub_comm]
  have hy' : y ∈ S := mem_closedBall.mpr le_rfl
  exact (hc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hd z hz).hasDerivWithinAt) hb hx hy').trans_eq (by ring)

theorem hasDerivAt_lp [NormedSpace 𝕜 E] {F : 𝕜 → Lp E p μ} {G : Lp E p μ}
    {f g d : 𝕜 → α → E} {x : 𝕜}
    (hf : ∀ᶠ z in 𝓝 x, F z =ᵐ[μ] f z) (hg : G =ᵐ[μ] g x)
    (hw : MemLp w p μ)
    (h : ∀ᶠ z in 𝓝 x, ∀ a, HasDerivAt (fun y => f y a) (g z a) z ∧
      HasDerivAt (fun y => g y a) (d z a) z ∧ ‖d z a‖ ≤ w a) :
    HasDerivAt F G x := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp h
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hsmall : ∀ᶠ y in 𝓝 x, ‖y - x‖ * ‖hw.toLp w‖ < ε :=
    ((continuous_id'.sub continuous_const).norm.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa))
  filter_upwards [hf, ball_mem_nhds x hr, hsmall] with y hfy hy hε'
  refine (norm_lp_le hw (sq_nonneg ‖y - x‖) ?_).trans ?_
  · filter_upwards [Lp.coeFn_sub (F y - F x) ((y - x) • G), Lp.coeFn_sub (F y) (F x),
      Lp.coeFn_smul (y - x) G, hfy, hf.self_of_nhds, hg] with a ha₁ ha₂ ha₃ h₁ h₂ h₃
    simp only [ha₁, Pi.sub_apply, ha₂, ha₃, Pi.smul_apply, h₁, h₂, h₃]
    exact mvt₂ (f := fun z => f z a) (g := fun z => g z a) (d := fun z => d z a)
      (fun z hz => hb hz a) hy
  · rw [sq, mul_right_comm]
    exact mul_le_mul_of_nonneg_right hε'.le (norm_nonneg _)

variable [NormedSpace ℂ E] [CompleteSpace E]

/-- Holomorphy in Lᵖ by local pointwise holomorphy and domination of representatives. -/
theorem differentiableAt_lp {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {F : U → Lp E p μ} {f : U → α → E} {x : U}
    (hw : MemLp w p μ)
    (h : ∀ᶠ z in 𝓝 x, F z =ᵐ[μ] f z ∧
      ∀ a, DifferentiableAt ℂ (fun y => f y a) z ∧ ‖f z a‖ ≤ w a) :
    DifferentiableAt ℂ F x := by
  obtain ⟨S, hS, hSo, hx⟩ := _root_.mem_nhds_iff.mp h
  suffices ht : Holo.Tested E F S ‖hw.toLp w‖ from
    (ht.differentiableOn hSo).differentiableAt (hSo.mem_nhds hx)
  intro u hu v hv z hz a b c K hK H
  apply norm_lp_le hw hK
  have he {y} (hy : y ∈ S) (r : ℂ) : r • F y =ᵐ[μ] r • f y :=
    (Lp.coeFn_smul ..).trans (EventuallyEq.rfl.smul (hS hy).1)
  filter_upwards [Lp.coeFn_add (a • F u + b • F v) (c • F z), Lp.coeFn_add (a • F u) (b • F v),
    he hu a, he hv b, he hz c] with i ei ei' eu ev ez
  rw [ei, Pi.add_apply, ei', Pi.add_apply, eu, ev, ez]
  exact H (fun y => f y i) (w i)
    (fun _ hy => ((hS hy).2 i).1.differentiableWithinAt)
    (fun _ hy => ((hS hy).2 i).2)

end General

/-! ## Kernel as a differentiable function in Lᵖ -/

variable {d : ℕ} {𝕜 E : Type} [NormedAddCommGroup E] [RCLike 𝕜]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℝ} {k : 𝕜 → V d → E} {z : 𝕜}

open Classical in
def asLp (p : ℝ≥0∞) (f : V d → E) : Space d p E :=
  if h : MemLp f p volume then h.toLp f else 0

omit [Fact (1 ≤ p)] in
theorem asLp_ae {f : V d → E} (hf : MemLp f p volume) : asLp p f =ᵐ[volume] f := by
  rw [asLp, dite_eq_left hf]
  exact hf.coeFn_toLp

theorem norm_lp_le_of_eLp {X : Space d p E} {f : V d → E} {C : ℝ}
    (hX : X =ᵐ[volume] f) (hC : 0 ≤ C)
    (hf : eLpNorm f p volume ≤ ENNReal.ofReal C) : ‖X‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_congr_ae hX]
  exact ENNReal.toReal_le_of_le_ofReal hC hf

variable [NormedSpace ℝ E] [NormedSpace 𝕜 E]

theorem Profile.lp_ae (h : IntegrableProfile m k) (hz : 0 < re z) :
    asLp p (k z) =ᵐ[volume] k z :=
  asLp_ae (h.memLp hz Fact.out)

theorem Profile.solution_coordLaplacian (h : IntegrableProfile m k) :
    IntegrableProfile (m + 2) (fun w => coordLaplacian (k w)) := by
  unfold coordLaplacian
  refine profile_sum _ fun i => ?_
  have h' := h.solution_diff [i, i]
  norm_num at h'
  exact h'

theorem Profile.deriv_lp (h : IntegrableProfile m k) (hz : 0 < re z) :
    HasDerivAt (fun w => asLp p (k w)) (asLp p (coordLaplacian (k z))) z := by
  obtain ⟨D, hd⟩ := h.solution_coordLaplacian.solution_coordLaplacian.eventually_weight hz
  refine hasDerivAt_lp (f := k) (g := fun w => coordLaplacian (k w))
    (d := fun w => coordLaplacian (coordLaplacian (k w)))
      ((eventually_re_pos hz).mono fun _ => h.lp_ae)
    (h.solution_coordLaplacian.lp_ae hz) ((memLp_weight (decay_exp d Fact.out)).const_mul D) ?_
  filter_upwards [eventually_re_pos hz, hd] with w hw hb x
  exact ⟨h.deriv hw x, h.solution_coordLaplacian.deriv hw x, hb x⟩

def decayPower (d : ℕ) (m : ℝ) (p : ℝ≥0∞) : ℝ :=
  (d * p.toReal⁻¹ - d - m) / 2

omit [NormedSpace ℝ E] in
theorem Envelope.lp_le {C t : ℝ} {f : V d → E} (h : Envelope t m (d + 1) f C)
    (hf : Continuous f) :
    ‖asLp p f‖ ≤ C * decayCost d (d + 1) p * t ^ decayPower d m p :=
  have hp := decay_exp d (show 1 ≤ p from Fact.out)
  norm_lp_le_of_eLp (asLp_ae (h.memLp hp hf))
    (mul_nonneg (mul_nonneg h.nonneg (decayCost_pos ..).le) (Real.rpow_nonneg h.pos.le _))
    (h.eLpNorm_le hp hf.aestronglyMeasurable)

theorem Profile.lp_le (h : IntegrableProfile m k) (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {z}, 0 < re z → z ∈ heatSector A →
      ‖asLp p (k z)‖ ≤ C * re z ^ decayPower d m p := by
  obtain ⟨B, hB, hb⟩ := h.envelope A
  exact ⟨_, mul_pos hB (decayCost_pos ..), fun hz hs => (hb hz hs).lp_le (h.smooth hz).continuous⟩

theorem solution_gaussianKernel (d : ℕ) : IntegrableProfile 0 (gaussianKernel (d := d) (𝕜 := 𝕜)) :=
  profile_gaussianKernel d _

end HeatKernel.KernelOperators

namespace HeatKernel

export KernelOperators
  (memLp_iteratedPartialDeriv_gaussianKernel integral_norm_iteratedPartialDeriv_gaussianKernel_le)

end HeatKernel

end

end OAI.Analysis
