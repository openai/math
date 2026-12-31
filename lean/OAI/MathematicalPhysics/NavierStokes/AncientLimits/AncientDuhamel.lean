module

public import OAI.MathematicalPhysics.NavierStokes.AncientLimits.Zoom
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Smoothing
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Constructions.HaarToSphere


open OAI.Analysis OAI.Analysis.Fourier.WeightedSobolev HeatKernel
open NormEstimates VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.AnalyticTranslation
open OAI.MathematicalPhysics.NavierStokes.BoundedMild
open OAI.MathematicalPhysics.NavierStokes.SobolevSolution

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace AncientLimits.Dot

open Filter Set _root_.MeasureTheory
open scoped Real Topology ENNReal

/-! ## Uniqueness of synthesis -/

section Spectrum

open scoped FastVector FastLp FastSob

open HartleySpace (cas_comm cas_le continuous_cas hartleyIntegral_congr integrable_cas
  continuous_hartleyIntegral norm_L2_sq)

variable {u : R3 → R3} {a : ℝ}

theorem duality {f : R3 → ℝ} {g : R3 → R3}
    (hf : Integrable f) (hg : Integrable g) :
    ∫ x, hartleyIntegral f x • g x = ∫ y, f y • hartleyIntegral g y := by
  have hc : Continuous (Function.uncurry cas) := by unfold Function.uncurry cas; fun_prop
  have hi := (hf.smul_prod hg).bdd_smul 2 hc.aestronglyMeasurable
    (Eventually.of_forall fun _ => HartleySpace.cas_le ..)
  calc
    _ = ∫ x, ∫ y, cas y x • f y • g x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [HartleySpace.cas_comm _ x, ← smul_assoc, integral_smul_const, hartleyIntegral]
    _ = ∫ y, ∫ x, cas y x • f y • g x := (integral_integral_swap hi).symm
    _ = _ := by simp_rw [smul_comm (cas _ _) (f _), integral_smul, hartleyIntegral]

/-- Hartley synthesis is injective on L¹. -/
public theorem ae_eq_of_synthesis (hu : Integrable u) {v : R3 → R3} (hv : Integrable v)
    (h : hartleyIntegral u = hartleyIntegral v) : u =ᵐ[volume] v := by
  refine ae_eq_of_integral_contDiff_smul_eq hu.locallyIntegrable hv.locallyIntegrable
    fun g hd hc => ?_
  obtain ⟨g', hg⟩ := HartleySpace.memSob_compact (k := 2)
    (hd.of_le (WithTop.coe_le_coe.mpr le_top)) hc
  have hi := g'.integrable_hartleyTransform (by decide)
  rw [← HartleySpace.coe_eq hd.continuous hg, ← HartleySpace.integral_eq hi,
    duality hi hu, duality hi hv, h]

public theorem HasCoeff.ae {c} (h : HasCoeff a u c) {σ} (hi : Integrable σ)
    (hs : hartleyIntegral σ = u) :
    c =ᵐ[volume] fun ξ => weight a ξ • σ ξ := by
  obtain ⟨τ, hi', hs', hτ⟩ := h
  exact hτ.trans ((ae_eq_of_synthesis hi' hi (hs'.trans hs.symm)).mono
    fun _ e => congrArg _ e)

/-- Uniqueness of the homogeneous coordinates. -/
public theorem HasCoeff.coeff_eq {c} (h : HasCoeff a u c) : coeff a u = c := by
  have hc := h.mem.hasCoeff
  obtain ⟨σ, hi, hs, hσ⟩ := h
  exact Lp.ext ((hc.ae hi hs).trans hσ.symm)

/-! ## Limits -/

/-- Reciprocal of the sum of the order 1 and order 2 weights. -/
def factor (ξ : R3) : ℝ := (weight 1 ξ + weight 2 ξ)⁻¹

theorem mem_factor : MemLp factor 2 volume := by
  unfold factor weight
  simp only [Real.rpow_one, Real.rpow_two]
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  generalize h : 2 * π = k
  have hk : 0 < k := h ▸ (by positivity)
  apply (integrable_fun_norm_addHaar (f := fun r => (k * r + (k * r) ^ 2)⁻¹ ^ 2) volume).mpr
  rw [finrank_euclideanSpace_fin]
  have hi := integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-2 : ℝ) < -1)
    (neg_lt_zero.mpr (inv_pos.mpr hk))
  refine IntegrableOn.congr_fun (hi.const_mul (k⁻¹ ^ 4)) (fun r (hr : 0 < r) => ?_)
    measurableSet_Ioi
  norm_num [Real.rpow_neg (by positivity : 0 ≤ r + k⁻¹)]
  field_simp
  ring

/-- Spectrum reconstruction formula from the sum of two weighted spectra. -/
def spectrum (z : SpatialL2 R3) (ξ : R3) : R3 :=
  factor ξ • z ξ

theorem synth_continuous (x : R3) :
    Continuous (fun z => hartleyIntegral (spectrum z) x) := by
  have hf : MemLp (cas x * factor) 2 volume := by
    refine mem_factor.of_le_mul (c := 2)
      ((HartleySpace.continuous_cas x).aestronglyMeasurable.mul mem_factor.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (HartleySpace.cas_le ..) (norm_nonneg _)
  refine ((ContinuousLinearMap.lsmul ℝ ℝ).lpPairing volume 2 2
    (hf.toLp _)).continuous.congr (fun z => ?_)
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with ξ h
  rw [h, ContinuousLinearMap.lsmul_apply, Pi.mul_apply, mul_smul]
  rfl

theorem integrable_spectrum (z : SpatialL2 R3) : Integrable (spectrum z) :=
  memLp_one_iff_integrable.mp (mem_factor.smul (Lp.memLp z))

theorem synthesis (h₁ : Mem 1 u) (h₂ : Mem 2 u) :
    hartleyIntegral (spectrum (coeff 1 u + coeff 2 u)) = u := by
  obtain ⟨σ, hi, hs, hσ⟩ := h₁.hasCoeff
  refine (HartleySpace.hartleyIntegral_congr ?_).trans hs
  filter_upwards [ae_weight_pos 1, ae_weight_pos 2, Lp.coeFn_add (coeff 1 u) (coeff 2 u),
    hσ, h₂.hasCoeff.ae hi hs] with ξ hξ₁ hξ₂ hs' h₁ h₂
  rw [spectrum, hs', Pi.add_apply, h₁, h₂, ← add_smul, factor,
    inv_smul_smul₀ (add_pos hξ₁ hξ₂).ne']

/-- Multiplication by a function is closed; extract a simultaneous a.e.
convergent subsequence. -/
theorem pass_relation
    {F : R3 → R3 → R3} (hf : ∀ ξ, Continuous (F ξ))
    {z c : SpatialL2 R3} {Z C : ℕ → SpatialL2 R3}
    (hz : Tendsto Z atTop (𝓝 z)) (hc : Tendsto C atTop (𝓝 c))
    (h : ∀ᶠ j in atTop, C j =ᵐ[volume] fun ξ => F ξ (Z j ξ)) :
    c =ᵐ[volume] fun ξ => F ξ (z ξ) := by
  obtain ⟨N, h⟩ := eventually_atTop.mp h
  have h' : ∀ᵐ ξ ∂volume, ∀ j ≥ N, C j ξ = F ξ (Z j ξ) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr (h j)
  obtain ⟨φ, hφ, hz⟩ := (tendstoInMeasure_of_tendsto_Lp hz).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hc⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hc.comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hz, hc, h'] with ξ hz hc h
  refine tendsto_nhds_unique_of_eventuallyEq hc
    (((hf ξ).tendsto _).comp (hz.comp hψ.tendsto_atTop)) ?_
  filter_upwards [(hφ.comp hψ).tendsto_atTop.eventually (eventually_ge_atTop N)] with j hj
  exact h _ hj

/-- Identify spectral limits from the pointwise limit. -/
public theorem identify {U : ℕ → R3 → R3}
    (h : ∀ x, Tendsto (fun j => U j x) atTop (𝓝 (u x)))
    (hs : ∀ a > 1 / 2, (∀ᶠ j in atTop, Mem a (U j)) ∧
      ∃ c, Tendsto (fun j => coeff a (U j)) atTop (𝓝 c)) :
    ∀ a > 1 / 2, Mem a u ∧ Tendsto (fun j => coeff a (U j)) atTop (𝓝 (coeff a u)) := by
  obtain ⟨m₁, z₁, h₁⟩ := hs 1 (by norm_num)
  obtain ⟨m₂, z₂, h₂⟩ := hs 2 (by norm_num)
  have he : hartleyIntegral (spectrum (z₁ + z₂)) = u := by
    funext x
    refine tendsto_nhds_unique_of_eventuallyEq
      (((synth_continuous x).tendsto _).comp (h₁.add h₂)) (h x) ?_
    filter_upwards [m₁, m₂] with j m₁ m₂ using congrFun (synthesis m₁ m₂) x
  intro a ha
  obtain ⟨m, c, hc⟩ := hs a ha
  have hs : HasCoeff a u c := by
    refine ⟨_, integrable_spectrum _, he, ?_⟩
    refine pass_relation (F := fun ξ v => weight a ξ • factor ξ • v)
      (by intro; fun_prop) (h₁.add h₂) hc ?_
    filter_upwards [m, m₁, m₂] with j m m₁ m₂
    exact m.hasCoeff.ae (integrable_spectrum _) (synthesis m₁ m₂)
  exact ⟨hs.mem, hs.coeff_eq.symm ▸ hc⟩

/-! ## Excluding the critical order by Sobolev embedding

We prove membership in L³ from order 1/2 by the layer-cake proof.
Estimate low frequencies in sup norm; on the set where the field
exceeds a level proportional to the cutoff frequency, charge its
squared size to the high frequencies, then integrate in the level.
-/

namespace Embedding
open Metric

variable {σ : R3 → R3} {t : ℝ}

theorem inv_ball (t : ℝ) :
    IntegrableOn (fun ξ : R3 => ‖ξ‖⁻¹) (ball 0 t) := by
  apply (integrableOn_fun_norm_addHaar (f := fun y => y⁻¹) volume).mpr
  rw [finrank_euclideanSpace_fin]
  refine (IntegrableOn.congr_fun (f := fun y => y) ?_
    (fun y hy => ?_) measurableSet_Ioo)
  · exact continuous_id.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · have := hy.1
    change y = y ^ 2 * y⁻¹
    field_simp

theorem scale (ht : 0 < t) :
    (∫ ξ : R3 in ball 0 t, ‖ξ‖⁻¹) = t ^ 2 * ∫ ξ : R3 in ball 0 1, ‖ξ‖⁻¹ := by
  have h := volume.setIntegral_comp_smul_of_pos (fun ξ : R3 => ‖ξ‖⁻¹) (ball 0 1) ht
  rw [_root_.smul_ball ht.ne', smul_zero, mul_one, Real.norm_of_nonneg ht.le,
    finrank_euclideanSpace_fin] at h
  simp only [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, integral_const_mul,
    smul_eq_mul] at h
  field_simp at h
  simpa using h.symm

-- Split 2 |σ| ≤ t |σ|² |ξ| + 1/(t |ξ|) and integrate.
theorem low
    (hw : Integrable (fun ξ => ‖σ ξ‖ ^ 2 * ‖ξ‖)) :
    ∃ K > 0, ∀ t > 0, ∀ x, ‖∫ ξ in ball 0 t, cas x ξ • σ ξ‖ ≤ K * t := by
  refine ⟨(∫ ξ, ‖σ ξ‖ ^ 2 * ‖ξ‖) + (∫ ξ : R3 in ball 0 1, ‖ξ‖⁻¹) + 1,
    add_pos_of_nonneg_of_pos (add_nonneg
      (integral_nonneg fun ξ => by positivity)
      (integral_nonneg fun ξ => by positivity)) one_pos, fun t ht x => ?_⟩
  have h₁ := (hw.integrableOn (s := ball 0 t)).const_mul t
  have h₂ := (inv_ball t).const_mul t⁻¹
  refine (norm_integral_le_of_norm_le (h₁.add h₂) ?_).trans ?_
  · filter_upwards [ae_restrict_of_ae (volume.ae_ne 0)] with ξ hξ
    calc
      _ = ‖cas x ξ‖ * ‖σ ξ‖ := norm_smul ..
      _ ≤ 2 * ‖σ ξ‖ := mul_le_mul_of_nonneg_right (HartleySpace.cas_le ..) (norm_nonneg _)
      _ ≤ _ := by
        simp only [Pi.add_apply]
        have := norm_pos_iff.mpr hξ
        field_simp
        linarith only [sq_nonneg (t * ‖σ ξ‖ * ‖ξ‖ - 1)]
  rw [integral_add' h₁ h₂, integral_const_mul, integral_const_mul, scale ht]
  field_simp
  exact le_trans (add_le_add_left (setIntegral_le_integral hw
    (Eventually.of_forall fun _ => by positivity)) _) (by linarith)

theorem plancherel (hi : Integrable σ) :
    (∫⁻ x, ENNReal.ofReal (‖hartleyIntegral σ x‖ ^ 2)) ≤
      ∫⁻ ξ, ENNReal.ofReal (‖σ ξ‖ ^ 2) := by
  -- If the right side is finite this is equality.
  by_cases h : (∫⁻ ξ, ENNReal.ofReal (‖σ ξ‖ ^ 2)) < ⊤
  swap
  · exact le_top.trans (not_lt.mp h)
  have hp : MemLp σ 2 volume :=
    (memLp_two_iff_integrable_sq_norm hi.1).mpr ⟨hi.1.norm.pow 2,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mpr h⟩
  have aux (f : SpatialL2 R3) {g : R3 → R3} (hfg : f =ᵐ[volume] g) :
      (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2)) = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [HartleySpace.norm_L2_sq, ofReal_integral_eq_lintegral_ofReal
      ((Lp.memLp f).norm.integrable_sq) (Eventually.of_forall fun _ => sq_nonneg _)]
    exact lintegral_congr_ae (hfg.mono fun _ he => by simp only [he])
  have e := hp.coeFn_toLp
  refine le_of_eq ((aux (hartley (hp.toLp _)) ?_).trans ?_)
  · rw [← HartleySpace.hartleyIntegral_congr e]
    exact HartleySpace.hartley_ae (hi.congr e.symm)
  · rw [HartleySpace.norm_hartley, aux _ e]

/-- Squared L² norm of σ in the superlevel H ≥ t. -/
def layer (σ : R3 → R3) (H : R3 → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ, (Iic (H ξ)).indicator (fun _ => ENNReal.ofReal (‖σ ξ‖ ^ 2)) t

theorem layers (hm : AEMeasurable σ volume) {H : R3 → ℝ} (hh : Measurable H) :
    ∫⁻ t in Ioi 0, layer σ H t = ∫⁻ ξ, ENNReal.ofReal (‖σ ξ‖ ^ 2 * H ξ) := by
  unfold layer
  rw [lintegral_lintegral_swap]
  · exact lintegral_congr (fun ξ => by
      rw [setLIntegral_indicator measurableSet_Iic, Iic_inter_Ioi, setLIntegral_const,
        Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul (sq_nonneg _)])
  · exact (hm.comp_snd.norm.pow_const 2).ennreal_ofReal.indicator
      (measurableSet_le measurable_fst (hh.comp measurable_snd))

-- Defray a superlevel in space by a superlevel in frequency.
theorem compare (hi : Integrable σ)
    (hs : hartleyIntegral σ = u) {K : ℝ} (hK : 0 < K)
    (h : ∀ t > 0, ∀ x, ‖∫ ξ in ball 0 t, cas x ξ • σ ξ‖ ≤ K * t)
    (t : ℝ) (ht : 0 < t) :
    layer u (fun x => ‖u x‖ / (2 * K)) t ≤ 4 * layer σ (‖·‖) t := by
  let s : Set R3 := (ball 0 t)ᶜ
  have hm := measurableSet_ball (x := (0 : R3)) (ε := t)
  let τ := s.indicator σ
  have hτ : Integrable τ := hi.indicator hm.compl
  have he : layer σ (‖·‖) t = ∫⁻ ξ, ENNReal.ofReal (‖τ ξ‖ ^ 2) := by
    refine lintegral_congr fun ξ => ?_
    simp only [τ, s, indicator, mem_Iic, mem_compl_iff, mem_ball_zero_iff, not_lt]
    split
    · rfl
    · simp
  rw [he]
  apply le_trans _ (mul_le_mul_right (plancherel hτ) _)
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun x => ?_
  simp only [indicator, mem_Iic]
  split
  case isFalse => exact zero_le
  rename_i hx
  have hlarge := (le_div_iff₀ (by positivity : 0 < 2 * K)).mp hx
  have herr : ‖u x - hartleyIntegral τ x‖ ≤ K * t := by
    rw [← hs, hartleyIntegral, hartleyIntegral, ← integral_sub
      (HartleySpace.integrable_cas hi _) (HartleySpace.integrable_cas hτ _)]
    refine le_trans (le_of_eq (congrArg norm ?_)) (h t ht x)
    rw [← integral_indicator hm]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    by_cases hξ : ξ ∈ ball (0 : R3) t <;> simp [τ, s, hξ]
  have hle : ‖u x‖ ≤ 2 * ‖hartleyIntegral τ x‖ := by
    linarith only [herr, hlarge, norm_sub_norm_le (u x) (hartleyIntegral τ x)]
  exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hle 2)).trans_eq
    (by rw [mul_pow, ENNReal.ofReal_mul (by norm_num)]; norm_num)

/-- Critical Sobolev embedding for the synthesis space. -/
public theorem embedding (hu : Mem (1 / 2) u) : MemLp u 3 volume := by
  obtain ⟨c, σ, hi, hs, hσ⟩ := hu
  have hw : Integrable (fun ξ => ‖σ ξ‖ ^ 2 * ‖ξ‖) := by
    refine (((Lp.memLp c).norm.integrable_sq).div_const (2 * π)).congr ?_
    filter_upwards [hσ] with ξ h
    rw [h, norm_smul, weight, ← Real.sqrt_eq_rpow, mul_pow, Real.norm_of_nonneg
      (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    field_simp
  have hc : Continuous u := hs ▸ HartleySpace.continuous_hartleyIntegral hi
  obtain ⟨K, hK, h⟩ := low hw
  have hle := setLIntegral_mono' (μ := volume) measurableSet_Ioi (compare hi hs hK h)
  rw [layers hc.aemeasurable (by fun_prop), lintegral_const_mul' _ _ (by simp),
    layers hi.aemeasurable (by fun_prop)] at hle
  have hi' : Integrable (fun x => ‖u x‖ ^ 2 * (‖u x‖ / (2 * K))) := by
    refine ⟨Continuous.aestronglyMeasurable (by fun_prop), (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun x => by positivity)).mpr (hle.trans_lt ?_)⟩
    exact ENNReal.mul_lt_top (by simp)
      ((hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun x => by positivity)).mp hw.hasFiniteIntegral)
  refine (integrable_norm_rpow_iff hc.aestronglyMeasurable (by simp) (by simp)).mp
    ((hi'.mul_const (2 * K)).congr (Eventually.of_forall fun x => ?_))
  norm_num
  field_simp

end Embedding

end Spectrum

open scoped FastNormed FastVector FastLp FastSob

/-! ## Estimates for Duhamel convergence -/

section Duhamel

variable {a ν : ℝ} {k : ℕ}

/-- Orders for the Duhamel argument. -/
structure Range (k : ℕ) (a : ℝ) : Prop where
  lower : 1 / 2 < a
  upper : a ≤ k
  order : 2 ≤ k

theorem Range.pos (h : Range k a) : 0 < a :=
  lt_trans (by norm_num) h.lower

theorem exists_range (h : 1 / 2 < a) : ∃ k, Range k a := by
  obtain ⟨k, hk⟩ := exists_nat_ge (max a 2)
  obtain ⟨ha, hk⟩ := max_le_iff.mp hk
  exact ⟨k, h, ha, by exact_mod_cast hk⟩

/-- Taking the homogeneous spectrum on Hᵏ. We use this within 'Range'. -/
def coord (a : ℝ) : Sobolev k R3 →L[ℝ] SpatialL2 R3 :=
  HartleySpace.hartleyTransform ∘L HartleySpace.scalar (.polynomial 0) (weight a)

theorem weight_le (h : Range k a) (ξ : R3) :
    weight a ξ ≤ Weight.polynomial k ξ := by
  rw [weight, Weight.polynomial_apply, ← Real.rpow_natCast _ k]
  let r := 2 * π * ‖ξ‖
  have hr : 0 ≤ r := by unfold r; positivity
  calc
    _ ≤ (√(1 + r ^ 2)) ^ a :=
      Real.rpow_le_rpow hr (Real.le_sqrt_of_sq_le (by linarith)) h.pos.le
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le
      (Real.one_le_sqrt.mpr (by linarith [sq_nonneg r])) h.upper

theorem coord_ae (h : Range k a) {f : Sobolev k R3} {φ} (hf : f.HasHartleyTransform φ) :
    coord a f =ᵐ[volume] fun ξ => weight a ξ • φ ξ := by
  refine (hf.scalar ?_ (C := 1) ?_).ae
  · unfold weight
    have := h.pos.le
    fun_prop
  · filter_upwards [ae_weight_pos a] with ξ hξ
    simpa [abs_of_pos hξ] using weight_le h ξ

theorem coord_spec (h : Range k a) (f : Sobolev k R3) :
    HasCoeff a f (coord a f) :=
  have hi := f.integrable_hartleyTransform h.order
  ⟨_, hi, HartleySpace.integral_eq hi, coord_ae h f.hasHart⟩

theorem gaussian (hν : 0 < ν) (ha : 0 < a) (t r : ℝ)
    (ht : 0 < t) (hr : 0 ≤ r) :
    r ^ a * Real.exp (-(ν * t) * r ^ 2) ≤
      (a / 2 / ν) ^ (a / 2) * t ^ (-(a / 2)) := by
  let x := ν * t * r ^ 2 / (a / 2)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  calc
    _ = ((a / 2 / ν) * t⁻¹ * x) ^ (a / 2) := by
      rw [show _ * x = r ^ 2 by unfold x; field_simp, ← Real.rpow_natCast_mul hr]
      ring_nf
    _ ≤ ((a / 2 / ν) * t⁻¹ * Real.exp x) ^ (a / 2) := by
      gcongr
      linarith only [Real.add_one_le_exp x]
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow ht.le, ← Real.exp_mul, Real.rpow_neg ht.le,
        show x * (a / 2) = ν * t * r ^ 2 by unfold x; field_simp]

theorem heat_est (h : Range k a) (hν : 0 < ν) :
    ∃ C ≥ 0, ∀ t > 0, ∀ f : Sobolev k R3,
      ‖coord a (HartleySpace.heat (ν * t) f)‖ ≤ C * t ^ (-(a / 2)) * ‖f.toL2‖ := by
  have := h.pos
  refine ⟨(a / 2 / ν) ^ (a / 2), by positivity, fun t ht f => ?_⟩
  simp only [HartleySpace.norm_toL2]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coord_ae h (f.hasHart.heat (mul_pos hν ht).le)] with ξ he
  simp only [he, smul_smul, norm_smul, weight, heatSymbol]
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (gaussian hν h.pos _ _ ht (by positivity)) (norm_nonneg _)

variable {L : ℕ → ℝ}

/-- The free term vanishes if started far back with the rescaled energy budget. -/
theorem heat_vanish (h : Range k a) (hν : 0 < ν) (hL : Tendsto L atTop atTop)
    (f : ℕ → Sobolev k R3) (B : ℝ)
    (hf : ∀ᶠ j in atTop, ‖(f j).toL2‖ ≤ B * (L j) ^ (1 / 4 : ℝ)) :
    Tendsto (fun j => coord a (HartleySpace.heat (ν * L j) (f j))) atTop (𝓝 0) := by
  obtain ⟨C, hC, he⟩ := heat_est h hν
  have ha : 0 < a / 2 - 1 / 4 := by linarith [h.lower]
  have ht := ((tendsto_rpow_neg_atTop ha).comp hL).const_mul (C * B)
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hf, hL.eventually (eventually_gt_atTop 0)] with j hf hj
  refine (he _ hj _).trans ((mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq ?_)
  rw [Function.comp_apply, neg_sub, sub_eq_add_neg, Real.rpow_add hj]
  ring

/-! ### Stokes integrals -/

/-- Dominated convergence on expanding intervals. -/
theorem truncated {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℕ → ℝ → E} {b : ℝ → ℝ} (hL : Tendsto L atTop atTop)
    (hi : IntegrableOn b (Ioi 0))
    (h : ∀ᶠ j in atTop, ContinuousOn (F j) (Ioc 0 (L j)) ∧
      ∀ t ∈ Ioc 0 (L j), ‖F j t‖ ≤ b t)
    (hc : ∀ t > 0, CauchySeq fun j => F j t) :
    ∃ z, Tendsto (fun j => ∫ t in Ioc 0 (L j), F j t) atTop (𝓝 z) := by
  refine ⟨∫ t in Ioi 0, atTop.limUnder (fun j => F j t), ?_⟩
  have he (j) : (∫ t in Ioc 0 (L j), F j t) =
      ∫ t in Ioi 0, (Ioc 0 (L j)).indicator (F j) t := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right Ioc_subset_Ioi_self]
  simp_rw [he]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi.abs ?_
  · filter_upwards [h] with j hj
    exact ((aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
      (hj.1.aestronglyMeasurable measurableSet_Ioc)).restrict
  · filter_upwards [h] with j hj
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    by_cases hm : t ∈ Ioc 0 (L j)
    · rw [indicator_of_mem hm]; exact (hj.2 _ hm).trans (le_abs_self _)
    · rw [indicator_of_notMem hm, norm_zero]; exact abs_nonneg _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine (hc t ht).tendsto_limUnder.congr' ?_
    filter_upwards [hL.eventually (eventually_ge_atTop t)] with j hj
    exact (indicator_of_mem (show t ∈ Ioc 0 (L j) from ⟨ht, hj⟩) _).symm

abbrev Mat3 := Mat 3 3 ℝ

theorem stokes_short (k : ℕ) (a : ℝ) (hν : 0 < ν) :
    ∃ C ≥ 0, ∀ t > 0, ∀ g : Sobolev k Mat3,
      ‖coord a (HartleySpace.stokes (ν * t) g)‖ ≤ C * t ^ (-(1 / 2 : ℝ)) * ‖g‖ := by
  have hν' : 0 ≤ (√ν)⁻¹ := by positivity
  have h := norm_nonneg (coord (k := k) a)
  refine ⟨_, mul_nonneg h hν', fun t ht g => ?_⟩
  refine ((coord a).le_opNorm _).trans ((mul_le_mul_of_nonneg_left
    (HartleySpace.norm_stokes_le (mul_pos hν ht) g) h).trans_eq ?_)
  simp only [Real.sqrt_mul hν.le, mul_inv, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, mul_assoc]

theorem stokes_toL2 {t : ℝ} (ht : 0 < t) (g : Sobolev k Mat3) :
    (HartleySpace.stokes t g).toL2 = stokesLp 2 2 t g.toL2 := by
  apply Lp.ext
  refine (HartleySpace.toL2_ae _).trans (EventuallyEq.trans ?_ (stokesLp_ae le_rfl ht _).symm)
  simp only [stokesTo_eq _ ht g, stokes_congr ht (HartleySpace.toL2_ae g)]
  exact EventuallyEq.rfl

/-- Large lag estimate by splitting the heat time in half. -/
theorem stokes_long (h : Range k a) (hν : 0 < ν) :
    ∃ C ≥ 0, ∀ t > 0, ∀ g : Sobolev k Mat3,
      ‖coord a (HartleySpace.stokes (ν * t) g)‖ ≤
        C * t ^ (-(a / 2) + -(1 / 2)) * ‖g.toL2‖ := by
  obtain ⟨C, hC, h⟩ := heat_est h (half_pos hν)
  obtain ⟨D, hD, h'⟩ := Shift.stokes_le ℝ 2 (half_pos hν)
  refine ⟨_, mul_nonneg hC hD.le, fun t ht g => ?_⟩
  have hp := mul_pos (half_pos hν) ht
  simp only [show ν * t = ν / 2 * t + ν / 2 * t by ring, HartleySpace.stokes_add hp.le hp]
  refine (h t ht _).trans ?_
  simp only [stokes_toL2 hp, Real.rpow_add ht, ← neg_div]
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ (h' ht) _)
    (by positivity)).trans_eq ?_
  ring

theorem stokes_cauchy (h : Range k a) (hν : 0 < ν)
    (g : ℕ → Sobolev k Mat3) (hg : CauchySeq fun j => (g j).toL2)
    {t : ℝ} (ht : 0 < t) :
    CauchySeq fun j => coord a (HartleySpace.stokes (ν * t) (g j)) := by
  obtain ⟨C, _, hh⟩ := stokes_long h hν
  rw [cauchySeq_iff_tendsto_dist_atTop_0] at hg ⊢
  have he := hg.const_mul (C * t ^ (-(a / 2) + -(1 / 2)))
  simp only [mul_zero] at he
  refine squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) he
  simp only [dist_eq_norm, ← ContinuousLinearMap.map_sub]
  exact hh t ht _

/-- DCT for the Duhamel source, parameterized by lag `t`.

* At bounded lags, the flux has controlled Sobolev norm; use `t^(-1/2)`.
* At large lags, combine L² decay with homogeneous smoothing;
  the exponent `-(a/2) - 1/2 - 1/4` is integrable precisely for a>1/2.
* For integrand convergence at fixed lag, L² convergence of flux suffices.
-/
theorem stokes_integral (h : Range k a) (hν : 0 < ν) (hL : Tendsto L atTop atTop)
    (g : ℕ → ℝ → Sobolev k Mat3) (A B : ℝ)
    (hg : ∀ᶠ j in atTop, ContinuousOn (g j) (Ioc 0 (L j)) ∧
      ∀ t ∈ Ioc 0 (L j), ‖g j t‖ ≤ A ∧ ‖(g j t).toL2‖ ≤ B * t ^ (-(1 / 4 : ℝ)))
    (hc : ∀ t > 0, CauchySeq fun j => (g j t).toL2) :
    ∃ z, Tendsto (fun j => ∫ t in Ioc 0 (L j),
      coord a (HartleySpace.stokes (ν * t) (g j t))) atTop (𝓝 z) := by
  obtain ⟨C, hC, short⟩ := stokes_short k a hν
  obtain ⟨D, hD, long⟩ := stokes_long h hν
  let p := -(a / 2) + -(1 / 2) + -(1 / 4)
  let b (t : ℝ) := if t ≤ 1 then C * A * t ^ (-(1 / 2 : ℝ))
                              else D * B * t ^ p
  refine truncated hL (b := b) ?_ ?_
    (fun t ht => stokes_cauchy h hν _ (hc t ht) ht)
  · rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    have h₁ : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).1
    have h₂ := integrableOn_Ioi_rpow_of_lt
      (show p < -1 by unfold p; linarith [h.lower]) one_pos
    apply IntegrableOn.union
    · exact IntegrableOn.congr_fun (h₁.const_mul (C * A))
        (fun _ ht => (ite_eq_left ht.2).symm) measurableSet_Ioc
    · exact IntegrableOn.congr_fun (h₂.const_mul (D * B))
        (fun _ ht => (ite_eq_right (not_le.mpr ht)).symm) measurableSet_Ioi
  · filter_upwards [hg] with j hj
    refine ⟨(coord a).continuous.comp_continuousOn
      (((HartleySpace.continuousOn_stokesTo _ _ _).comp (by fun_prop)
        (fun _ ht => mul_pos hν ht.1)).clm_apply hj.1),
      fun t ht => ?_⟩
    obtain ⟨h₁, h₂⟩ := hj.2 t ht
    have := ht.1
    unfold b
    split
    · exact (short _ ht.1 _).trans
        ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq (by ring))
    · refine (long _ ht.1 _).trans
        ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq ?_)
      rw [show t ^ p = _ from Real.rpow_add ht.1 _ _]
      ring

end Duhamel

open SobolevSolution (two_four)

/-! ## Application to zooms -/

theorem lag {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℝ} {u v F : ℝ → X} {G : ℝ → ℝ → X}
    (h : Volterra.Formula d u v G) (hd : 0 ≤ d)
    (he : ∀ t ∈ Ioc 0 d, G d (d - t) = -F t) :
    u d = v d - ∫ t in Ioc 0 d, F t := by
  have change_var : (∫ t in Ioc 0 d, G d (d - t)) = ∫ t in 0..d, G d t := by
    rw [← intervalIntegral.integral_of_le hd, intervalIntegral.integral_comp_sub_left,
      sub_self, sub_zero]
  rw [h.eqn (right_mem_Icc.mpr hd), ← change_var,
    setIntegral_congr_fun measurableSet_Ioc he, integral_neg, sub_eq_add_neg]

variable {ν B : ℝ}

/-- Lift of zoom slices to Hᵏ (to be used on the open lifespan). -/
def high (k : ℕ) (z : Zoom ν B) (s : ℝ) : Sobolev k R3 :=
  HartleySpace.ofFn (.polynomial k) (z.u s)

def flux (k : ℕ) (z : Zoom ν B) (s : ℝ) : Sobolev k Mat3 :=
  HartleySpace.outer (high k z s) (high k z s)

variable {k : ℕ} {z : Zoom ν B} {s t : ℝ}
variable (hν : 0 < ν) (hk : 2 ≤ k)

section
include hν hk

theorem high_eq (hs : s ∈ Ioo z.start 0) (x : R3) :
    high k z s x = z.u s x := by
  obtain ⟨hl, hu⟩ := z.step hν le_rfl ⟨hs.1.le, hs.2⟩
  rw [high, hu]
  exact SobolevSolution.solLift_apply (SobolevSolution.good_polynomial (by decide : 2 ≤ 3))
    (SobolevSolution.good_polynomial hk) hν (sub_pos.mpr hs.1) hl x

theorem step (hs : z.start < s) (ht : t ∈ Ico s 0) :
    ↑(t - s : ℝ) < SobolevSolution.lifespan ν 1 (high k z s) ∧
    high k z t = SobolevSolution.solution ν 1 (high k z s) (t - s) := by
  have hs' := lt_of_le_of_lt ht.1 ht.2
  obtain ⟨he, h⟩ := SobolevSolution.compatible (SobolevSolution.good_polynomial (by decide : 2 ≤ 3))
    (SobolevSolution.good_polynomial hk) hν 1 (fun x => (high_eq hν hk ⟨hs, hs'⟩ x).symm)
  obtain ⟨hlt, hu⟩ := z.step hν hs.le ht
  refine ⟨he ▸ hlt, ?_⟩
  rw [high, hu]
  exact (h (t - s) (sub_nonneg.mpr ht.1) hlt).1

theorem continuousOn_high (z : Zoom ν B) :
    ContinuousOn (high k z) (Ioo z.start 0) := by
  intro t ht
  obtain ⟨s, hs, hst⟩ := exists_between ht.1
  obtain ⟨b, htb, hb⟩ := exists_between ht.2
  have hl := (step hν hk hs ⟨(hst.trans htb).le, hb⟩).1
  have h := (SobolevSolution.lwp ℝ (w := .polynomial k) hk hν 1).continuous hl
  have hc : ContinuousOn (high k z) (Ioo s b) := by
    refine (h.comp (f := fun t => t - s) (by fun_prop) ?_).congr ?_
    · exact fun u hu => ⟨sub_nonneg.mpr hu.1.le, sub_le_sub hu.2.le le_rfl⟩
    · exact fun u hu => (step hν hk hs ⟨hu.1.le, hu.2.trans hb⟩).2
  exact (hc.continuousAt (Ioo_mem_nhds hst htb)).continuousWithinAt

/-- Duhamel in homogeneous coordinates, using lag as variable. -/
theorem formula (a : ℝ) {d : ℝ} (hd : 0 ≤ d) (hs : s < 0) (h : z.start < s - d) :
    coord a (high k z s) = coord a (HartleySpace.heat (ν * d) (high k z (s - d))) -
      ∫ t in Ioc 0 d, coord a (HartleySpace.stokes (ν * t) (flux k z (s - t))) := by
  have he := step hν hk h ⟨sub_le_self _ hd, hs⟩
  rw [sub_sub_cancel] at he
  have hw := SobolevSolution.lwp ℝ (w := .polynomial k) hk hν 1
  have hv := (hw.formula he.1).map (coord a)
  refine (congrArg (coord a) he.2).trans (lag hv hd (fun t ht => ?_))
  have hr : s - t ∈ Ico (s - d) 0 :=
    ⟨sub_le_sub le_rfl ht.2, (sub_lt_self _ ht.1).trans hs⟩
  simp only [SobolevSolution.kernel_flux_zero, one_smul, ContinuousLinearMap.map_neg, sub_sub_cancel,
    flux, (step hν hk h hr).2, show s - t - (s - d) = d - t by ring]

end

variable {a : ℝ}
include hν

include hk in
theorem high_toL2 (hs : s ∈ Ioo z.start 0) :
    (high k z s).toL2 = (z.u s).toL2 := by
  apply Lp.ext
  refine (HartleySpace.toL2_ae _).trans
    (EventuallyEq.trans (Eventually.of_forall (high_eq hν hk hs)) (HartleySpace.toL2_ae _).symm)

theorem high_coord (h : Range k a) (hs : s ∈ Ioo z.start 0) :
    HasCoeff a (z.v s) (coord a (high k z s)) := by
  rw [z.v_eq, ← funext (high_eq hν h.order hs)]
  exact coord_spec h _

include hk

theorem high_four (hs : s ∈ Ioo z.start 0) :
    (high k z s).toLp 4 = (z.u s).toLp 4 :=
  Lp.ext ((HartleySpace.toLp_ae (w := .polynomial k) hk two_four _).trans
    (EventuallyEq.trans (Eventually.of_forall (high_eq hν hk hs))
      (HartleySpace.toLp_ae (by decide) two_four _).symm))

theorem flux_lp (hs : s ∈ Ioo z.start 0) :
    (flux k z s).toL2 = outerLp 4 4 2 ℝ ((z.u s).toLp 4) ((z.u s).toLp 4) := by
  simp only [flux, SobolevSolution.outer_four (w := .polynomial k) hk, high_four hν hk hs]

/-- Flux bounds away from both endpoints: high norm controlled,
low norm decaying (here `t` any positive lower bound for `-s`). -/
theorem flux_bounds (hB : 0 < B) {b : ℝ} (hb : b < 0) :
    ∃ A D, ∀ (z : Zoom ν B) (s), z.start < s - 1 → s ≤ b → ∀ t ∈ Ioc 0 (-s),
      ‖flux k z s‖ ≤ A ∧ ‖(flux k z s).toL2‖ ≤ D * t ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C, four⟩ := Zoom.four hν hB
  let Q := outerLp 4 4 2 ℝ
  obtain ⟨d, hd, A, h⟩ := SobolevSolution.flux_short ℝ (SobolevSolution.good_polynomial hk) hν 1
    (C * (-b) ^ (-1 / 8 : ℝ))
  refine ⟨A, ‖Q‖ * C * C, fun z s hs hsb t ht => ?_⟩
  have hv : s ∈ Ioo z.start 0 := ⟨hs.trans (sub_one_lt _), hsb.trans_lt hb⟩
  constructor
  · have h₁ : z.start < s - d := hs.trans (by linarith only [hd.2])
    have h₂ : s - d ≤ s := sub_le_self _ hd.1.le
    have he := step hν hk h₁ ⟨h₂, hv.2⟩
    rw [sub_sub_cancel] at he
    rw [flux, he.2]
    refine h _ ?_ he.1
    have hr : s - d ∈ Ioo z.start 0 := ⟨h₁, h₂.trans_lt hv.2⟩
    rw [high_four hν hk hr]
    exact four z _ hr _ ⟨neg_pos.mpr hb, neg_le_neg (h₂.trans hsb)⟩
  · have hf := four z s hv t ht
    simp only [flux_lp hν hk hv]
    refine (Q.le_of_opNorm₂_le_of_le le_rfl hf hf).trans_eq ?_
    simp only [show -(1 / 4 : ℝ) = -1 / 8 + -1 / 8 by norm_num, Real.rpow_add ht.1]
    ring

omit hk

/-! ## Convergence -/

/-- The spectra converge (to some limit), along any convergent sequence
of times with strictly negative limit. -/
theorem spectral_limits (hB : 0 < B)
    {Z : ℕ → Zoom ν B} (hz : Shrinks Z) {v : ℝ → Profile} (hv : Tracks Z v)
    {S : ℕ → ℝ} (hs : s < 0) (hS : Tendsto S atTop (𝓝 s))
    (a : ℝ) (ha : 1 / 2 < a) :
    (∀ᶠ j in atTop, Mem a ((Z j).v (S j))) ∧
    ∃ c, Tendsto (fun j => coeff a ((Z j).v (S j))) atTop (𝓝 c) := by
  obtain ⟨k, h⟩ := exists_range ha
  let C := B * B ^ (1 / 4 : ℝ)
  -- Run Duhamel from time Sⱼ − Lⱼ to Sⱼ. Lⱼ is half the zoom lifespan;
  -- the integration interval stays uniformly away from both endpoints.
  let L (j) := -(Z j).start / 2
  have hp j : 0 ≤ L j :=
    div_nonneg (neg_nonneg.mpr (Z j).start_neg.le) zero_le_two
  have hL : Tendsto L atTop atTop :=
    (tendsto_neg_atBot_atTop.comp hz.start).atTop_div_const (by norm_num)
  have hneg := hS.eventually (gt_mem_nhds hs)
  obtain ⟨b, hsb, hb⟩ := exists_between hs
  have good : ∀ᶠ j in atTop, ∀ t ∈ Icc 0 (L j),
      S j - t ∈ Ioo (Z j).start 0 ∧ (Z j).start < S j - t - 1 ∧ S j - t ≤ b := by
    filter_upwards [(hL.atTop_add hS).eventually (eventually_gt_atTop 1),
      hS.eventually (gt_mem_nhds hsb)] with j h2 h3 t ht
    have hu : S j - t ≤ b := (sub_le_self _ ht.1).trans h3.le
    have hlo : (Z j).start < S j - t - 1 := by
      unfold L at ht h2
      linarith only [ht.2, h2]
    exact ⟨⟨hlo.trans (sub_one_lt _), hu.trans_lt hb⟩, hlo, hu⟩
  have hcoord : ∀ᶠ j in atTop, HasCoeff a ((Z j).v (S j)) (coord a (high k (Z j) (S j))) := by
    filter_upwards [good] with j hj
    have ht := (hj 0 ⟨le_rfl, hp j⟩).1
    rw [sub_zero] at ht
    exact high_coord hν h ht
  -- Free term from the energy budget.
  let f j := high k (Z j) (S j - L j)
  have free : Tendsto (fun j => coord a (HartleySpace.heat (ν * L j) (f j))) atTop (𝓝 0) := by
    refine heat_vanish h hν hL f (C * 2 ^ (1 / 4 : ℝ)) ?_
    filter_upwards [good] with j hj
    have ht := (hj _ ⟨hp j, le_rfl⟩).1
    simp only [f, high_toL2 hν h.order ht, mul_assoc, ← Real.mul_rpow zero_le_two (hp j),
      show 2 * L j = -(Z j).start by unfold L; ring]
    exact (Z j).energy hν ⟨ht.1.le, ht.2⟩
  -- Integral term. Fixed-lag convergence by L⁴ convergence and the tensor law.
  -- Flux bounds on the whole interval let us apply DCT (stokes_integral).
  let G j t := flux k (Z j) (S j - t)
  have pointwise (t : ℝ) (ht : 0 < t) : CauchySeq fun j => (G j t).toL2 := by
    obtain ⟨_, hu⟩ := lp_vary hν hB 4 (by norm_num) Z hz hv (s - t)
      ((sub_lt_self _ ht).trans hs) _ (hS.sub_const t)
    have hQ : Continuous fun u => outerLp 4 4 2 ℝ u u := by fun_prop
    refine (((hQ.tendsto _).comp hu).congr' ?_).cauchySeq
    filter_upwards [good, hL.eventually (eventually_ge_atTop t)] with j hj hj'
    dsimp only [Function.comp_apply]
    rw [((Z j).lp_v two_four _).2]
    exact (flux_lp hν h.order (hj t ⟨ht.le, hj'⟩).1).symm
  have conv : ∃ c, Tendsto (fun j => ∫ t in Ioc 0 (L j),
      coord a (HartleySpace.stokes (ν * t) (G j t))) atTop (𝓝 c) := by
    obtain ⟨A, D, bounds⟩ := flux_bounds hν h.order hB hb
    refine stokes_integral h hν hL G A D ?_ pointwise
    filter_upwards [good, hneg] with j hj hj'
    have hc : ContinuousOn (fun t => high k (Z j) (S j - t)) (Ioc 0 (L j)) :=
      (continuousOn_high hν h.order (Z j)).comp (by fun_prop)
        (fun _ ht => (hj _ ⟨ht.1.le, ht.2⟩).1)
    refine ⟨(HartleySpace.outer.continuous.comp_continuousOn hc).clm_apply hc, fun t ht => ?_⟩
    obtain ⟨_, hw, hx⟩ := hj t ⟨ht.1.le, ht.2⟩
    have ht' : t ≤ -(S j - t) := by linarith only [show S j < 0 from hj']
    exact bounds _ _ hw hx t ⟨ht.1, ht'⟩
  -- Subtract.
  obtain ⟨c, hc⟩ := conv
  refine ⟨hcoord.mono fun _ h => h.mem, _, (free.sub hc).congr' ?_⟩
  filter_upwards [good, hneg, hcoord] with j hj hj' hcoord
  rw [hcoord.coeff_eq]
  exact (formula hν h.order a (hp j) hj' (hj _ ⟨hp j, le_rfl⟩).1.1).symm

/-- Homogeneous Sobolev convergence in C on compact subintervals. -/
public theorem converges (hB : 0 < B) {z : ℕ → Zoom ν B} (hz : Shrinks z)
    {v : ℝ → Profile} (hv : Tracks z v) (a : ℝ) (ha : 1 / 2 < a) :
    Converges (fun w => Mem a w) (fun w => coeff a w) z v := by
  refine upgrade hz hv ?_ ?_
  · intro z
    obtain ⟨_, h⟩ := exists_range ha
    exact ⟨fun _ hs => (high_coord hν h hs).mem,
      ((coord a).continuous.comp_continuousOn (continuousOn_high hν h.order z)).congr
        (fun _ hs => (high_coord hν h hs).coeff_eq)⟩
  · intro Z hz hv s hs S hS
    refine identify ?_ (spectral_limits hν hB hz hv hs hS) a ha
    intro x
    exact ((continuous_eval_const x).tendsto _).comp (hv s hs tendsto_id hS)

end AncientLimits.Dot

end

end OAI.MathematicalPhysics.NavierStokes
