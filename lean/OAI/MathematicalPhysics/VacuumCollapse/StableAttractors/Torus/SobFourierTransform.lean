module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobTotal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import Mathlib.Analysis.Fourier.FourierTransform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierMoment -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import Mathlib.Data.Set.Finite.List

-- internal

/-!
# Euclidean transform: basic identities and decay

Convention: `ft f ξ = ∫ exp(-i ξ·x) f(x) dx`. See also Euclid for inversion
and Plancherel via the mathlib inner-product-space theory. Here we use a few
mathlib identities stated directly for general characters; for derivatives
we work in coordinates, using IBP and IntJet.

* Regularity versus moments up to any finite order.
* Quantitative power decay from integrable derivatives.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open MeasureTheory Filter
open scoped Real ContDiff ComplexConjugate Topology

variable {d : ℕ} {f g : X d → ℂ}

-- begin internal

open VectorFourier

private lemma dot_cts :
    Continuous fun x : X d × X d => dotProductBilin ℝ ℝ x.1 x.2 :=
  continuous_fst.dotProduct continuous_snd

private lemma ft_probChar :
    (ft : (X d → ℂ) → X d → ℂ) = fourierIntegral Real.probChar volume (dotProductBilin ℝ ℝ) := by
  funext f ξ
  rw [fourierIntegral_probChar]
  simp [ft, wave, dotProduct_comm ξ, mul_comm Complex.I]

-- end internal

theorem integrable_wave (hf : Integrable f) (ξ : X d) :
    Integrable (fun x => wave ξ x * f x) := /-impl-/ by
  exact hf.bdd_mul (continuous_wave_right _).aestronglyMeasurable
    (.of_forall fun _ => (norm_wave ..).le)

theorem norm_ft_le (f : X d → ℂ) (ξ : X d) : ‖ft f ξ‖ ≤ ∫ x, ‖f x‖ := /-impl-/ by
  rw [ft_probChar]
  exact norm_fourierIntegral_le_integral_norm ..

theorem ft_congr (h : f =ᵐ[volume] g) : ft f = ft g := /-impl-/ by
  rw [ft_probChar]
  exact fourierIntegral_congr_ae _ _ _ h

theorem continuous_ft (hf : Integrable f) : Continuous (ft f) := /-impl-/ by
  rw [ft_probChar]
  exact fourierIntegral_continuous Real.continuous_probChar dot_cts hf

theorem ft_zero (f : X d → ℂ) : ft f 0 = ∫ x, f x := /-impl-/ by
  simp [ft]

theorem ft_add (hf : Integrable f) (hg : Integrable g) :
    ft (fun x => f x + g x) = ft f + ft g := /-impl-/ by
  rw [ft_probChar]
  exact fourierIntegral_add Real.continuous_probChar dot_cts hf hg

theorem ft_sub (hf : Integrable f) (hg : Integrable g) :
    ft (fun x => f x - g x) = ft f - ft g := /-impl-/ by
  funext ξ
  simp only [ft, mul_sub]
  exact integral_sub (integrable_wave hf _) (integrable_wave hg _)

theorem ft_const_mul (c : ℂ) (f : X d → ℂ) :
    ft (fun x => c * f x) = fun ξ => c * ft f ξ := /-impl-/ by
  rw [ft_probChar]
  exact fourierIntegral_const_smul _ _ _ f c

theorem ft_smul {R : Type*} [NormedField R] [NormedAlgebra R ℂ] (c : R) (f : X d → ℂ) :
    ft (fun x => c • f x) = c • ft f := /-impl-/ by
  funext ξ
  simp only [Pi.smul_apply, Algebra.smul_def, ft_const_mul]

theorem ft_sum {ι : Type*} (t : Finset ι) {f : ι → X d → ℂ} (hf : ∀ i ∈ t, Integrable (f i)) :
    ft (fun x => ∑ i ∈ t, f i x) = ∑ i ∈ t, ft (f i) := /-impl-/ by
  funext ξ
  simp only [ft, Finset.mul_sum, Finset.sum_apply]
  exact integral_finsetSum _ fun i hi => integrable_wave (hf i hi) _

theorem ft_conj (f : X d → ℂ) :
    ft (fun x => conj (f x)) = fun ξ => conj (ft f (-ξ)) := /-impl-/ by
  funext ξ
  simp [ft, ← integral_conj, conj_wave]

theorem ft_reflect (f : X d → ℂ) : ft (fun x => f (-x)) = fun ξ => ft f (-ξ) := /-impl-/ by
  funext ξ
  rw [ft, ft]
  conv_lhs => rw [← integral_neg_eq_self]
  simp only [wave_neg, neg_neg]

theorem ft_translate (f : X d → ℂ) (a : X d) :
    ft (fun x => f (x+a)) = fun ξ => wave ξ a * ft f ξ := /-impl-/ by
  rw [ft_probChar]
  simpa [Circle.smul_def, Real.probChar_apply, wave, dotProduct_comm a, mul_comm Complex.I] using!
    fourierIntegral_comp_add_right Real.probChar volume (dotProductBilin ℝ ℝ) f a

theorem ft_wave_mul (η : X d) (f : X d → ℂ) :
    ft (fun x => wave η x * f x) = fun ξ => ft f (ξ-η) := /-impl-/ by
  simp [funext_iff, ft, neg_sub, wave_sub_left, mul_assoc, mul_left_comm]

/-! Dilations. -/

/-- Transport under a positive diagonal dilation. -/
theorem integral_dilate_pi {r : X d} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g h : X d → E} (hr : ∀ i, 0 < r i) (he : ∀ x, g (r*x) = h x) :
    (∫ x, g x) = (∏ i, r i) • (∫ x, h x) ∧ (Integrable g ↔ Integrable h) := /-impl-/ by
  have hp : 0 < ∏ i, r i := Finset.prod_pos (fun _ _ => hr _)
  have hm := Real.smul_map_diagonal_volume_pi (D := r) (by simpa using hp.ne')
  have hm' : (Matrix.toLin' (Matrix.diagonal r) : X d → X d) = fun x => r * x := by
    funext x i; simp [Matrix.mulVec_diagonal]
  rw [hm', Matrix.det_diagonal, abs_of_pos hp] at hm
  have em : MeasurableEmbedding fun x => r*x :=
    Continuous.measurableEmbedding (by fun_prop)
      fun _ _ e => funext fun i => mul_left_cancel₀ (hr i).ne' (congrFun e i)
  constructor
  · conv_lhs => rw [← hm]
    simp [integral_smul_measure, em.integral_map, hp.le, he]
  · conv_lhs => rw [← hm]
    simp [integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top, em.integrable_map_iff,
      Function.comp_def, he]

theorem ft_dilate_pi (f : X d → ℂ) {r : X d} (hr : ∀ i, 0 < r i) :
    ft (fun x => f (x / r)) = fun ξ => (∏ i, r i) • ft f (ξ * r) := /-impl-/ by
  funext ξ
  refine (integral_dilate_pi hr (fun x => ?_)).1
  have he : r * x / r = x := funext fun i => mul_div_cancel_left₀ _ (hr i).ne'
  simp [he, wave, dotProduct, mul_assoc]

theorem ft_dilate (f : X d → ℂ) {r : ℝ} (hr : 0 < r) :
    ft (fun x => f (r⁻¹ • x)) = fun ξ => r^d • ft f (r • ξ) := /-impl-/ by
  have e (x : X d) (c : ℝ) : x * (fun _ => c) = c • x := funext fun i => mul_comm ..
  have i : ((fun _ => r) : X d)⁻¹ = fun _ => r⁻¹ := rfl
  simpa [div_eq_mul_inv, i, e] using ft_dilate_pi f (r := fun _ => r) (fun _ => hr)

/-! Transposition and convolution. -/

theorem integral_mul_ft (hf : Integrable f) (hg : Integrable g) :
    (∫ x, f x * ft g x) = ∫ x, ft f x * g x := /-impl-/ by
  have he : (dotProductBilin ℝ ℝ : X d →ₗ[ℝ] X d →ₗ[ℝ] ℝ).flip = dotProductBilin ℝ ℝ :=
    LinearMap.ext fun x => LinearMap.ext fun y => dotProduct_comm y x
  simpa only [he, ft_probChar, smul_eq_mul] using
    (integral_fourierIntegral_smul_eq_flip Real.continuous_probChar dot_cts hf hg).symm

theorem ift_eq (f : X d → ℂ) (x : X d) : ift f x = cvol d • ft f (-x) := /-impl-/ by
  simp [ift, ft, wave_comm _ x]

-- begin internal

private lemma ft_mul_ft (hf : Integrable f) (hg : Integrable g) (x : X d) :
    ft (fun y => f y * ft g y) x = ∫ y, ft f (x+y) * g y := by
  rw [ft]
  simp only [← mul_assoc]
  rw [integral_mul_ft (integrable_wave hf _) hg, ft_wave_mul]
  simp [add_comm]

-- end internal

theorem ift_mul_ft (hf : Integrable f) (hg : Integrable g) (x : X d) :
    ift (fun ξ => f ξ * ft g ξ) x = ∫ y, ift f (x-y) * g y := /-impl-/ by
  simp only [ift_eq, smul_mul_assoc, integral_smul, ft_mul_ft hf hg]
  simp [sub_eq_add_neg, add_comm]

theorem ft_mul_ift (hf : Integrable f) (hg : Integrable g) (ξ : X d) :
    ft (fun x => f x * ift g x) ξ = cvol d • ∫ η, ft f (ξ-η) * g η := /-impl-/ by
  have he (a : X d) : ft g (-a) = ft (fun x => g (-x)) a := by rw [ft_reflect]
  simp only [ift_eq, mul_smul_comm, he, ft_smul, Pi.smul_apply, ft_mul_ft hf hg.comp_neg]
  congr 1
  rw [← integral_neg_eq_self]
  simp [sub_eq_add_neg]

theorem ft_eq (f : X d → ℂ) (ξ : X d) : ft f ξ = (cvol d)⁻¹ • ift f (-ξ) := /-impl-/ by
  rw [ift_eq, neg_neg, inv_smul_smul₀ (cvol_pos _).ne']

theorem norm_ift_le (f : X d → ℂ) (x : X d) : ‖ift f x‖ ≤ cvol d * ∫ ξ, ‖f ξ‖ := /-impl-/ by
  rw [ift_eq, norm_smul, Real.norm_of_nonneg (cvol_nonneg _)]
  exact mul_le_mul_of_nonneg_left (norm_ft_le ..) (cvol_nonneg _)

theorem continuous_ift (hf : Integrable f) : Continuous (ift f) := /-impl-/ by
  rw [funext (ift_eq f)]
  exact (continuous_const (y := cvol d)).smul ((continuous_ft hf).comp continuous_neg)

theorem integrable_ift_iff : Integrable (ift f) ↔ Integrable (ft f) := /-impl-/ by
  constructor
  · intro h
    rw [funext (ft_eq f)]
    exact h.comp_neg.smul (cvol d)⁻¹
  · intro h
    rw [funext (ift_eq f)]
    exact h.comp_neg.smul (cvol d)

/-! Derivatives on the input. -/

theorem ft_pd (hf : Differentiable ℝ f) (hi : Integrable f) (i : Fin d)
    (hd : Integrable (pd i f)) (ξ : X d) :
    ft (pd i f) ξ = Complex.I * ξ i * ft f ξ := /-impl-/ by
  calc
    _ = -∫ x, pd i (wave (-ξ)) x * f x := by
      apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable _
        (integrable_wave hd _) (integrable_wave hi _)
        (fun x _ => (contDiff_wave_right _).differentiable one_ne_zero x) (fun x _ => hf x)
      change Integrable fun x => pd i (wave (-ξ)) x * f x
      simp_rw [pd_wave, mul_assoc]
      exact ((integrable_wave hi _).const_mul _).const_mul _
    _ = _ := by simp [ft, pd_wave, mul_assoc, integral_neg, integral_const_mul]

theorem ft_pds (w : List (Fin d)) (hf : ContDiff ℝ w.length f)
    (hi : ∀ v : List (Fin d), v.length ≤ w.length → Integrable (pds v f))
    (ξ : X d) :
    ft (pds w f) ξ = (w.map fun i => Complex.I * ξ i).prod * ft f ξ := /-impl-/ by
  induction w with
  | nil => simp
  | cons i w ih =>
    have hd : Differentiable ℝ (pds w f) := by
      intro x
      have hx : CAt (i :: w).length f x := hf.contDiffAt
      exact (hx.pds w (by simp [add_comm])).diff le_rfl
    rw [pds_cons, ft_pd hd (hi w (by simp)) _ (hi (i :: w) le_rfl),
      ih (hf.of_le (by simp)) (fun v hv => hi v (hv.trans (by simp)))]
    simp [mul_assoc]

/-- Quantitative decay estimate, uniform from absolute integral bounds. -/
theorem norm_ft_decay (d n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : X d → ℂ} {a : ℝ}, ContDiff ℝ n f →
      (∀ w : List (Fin d), w.length ≤ n → Mass volume (pds w f) a) →
      ∀ ξ, ‖ft f ξ‖ ≤ C * a * (br ξ ^ n)⁻¹ := /-impl-/ by
  refine ⟨(4*(d+1 : ℝ))^n, by positivity, fun {f a} hf hi ξ => ?_⟩
  refine decay_of_pdsSymbol ξ n fun w hw => ?_
  rw [pdsSymbol, ← ft_pds w (hf.of_le (by exact_mod_cast hw))
    (fun v hv => (hi v (hv.trans hw)).1)]
  exact (norm_ft_le ..).trans (hi w hw).2

theorem norm_ft_decay_of_integrable {n : ℕ} (hf : ContDiff ℝ n f)
    (hi : ∀ w : List (Fin d), w.length ≤ n → Integrable (pds w f)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ, ‖ft f ξ‖ ≤ C * (br ξ ^ n)⁻¹ := /-impl-/ by
  obtain ⟨a, ha⟩ := ((List.finite_length_le (Fin d) n).image (fun w => ∫ x, ‖pds w f x‖)).bddAbove
  obtain ⟨C, hC, h⟩ := norm_ft_decay d n
  exact ⟨C * max a 1, by positivity, h hf fun w hw =>
    ⟨hi w hw, le_max_of_le_left (ha (Set.mem_image_of_mem _ hw))⟩⟩

theorem integrable_ft (hf : ContDiff ℝ (d+1 : ℕ) f)
    (hi : ∀ w : List (Fin d), w.length ≤ d+1 → Integrable (pds w f)) :
    Integrable (ft f) := /-impl-/ by
  obtain ⟨C, _, hdec⟩ := norm_ft_decay_of_integrable hf hi
  have hs : (-((d+1 : ℕ) : ℝ)) < -(d : ℝ) := by push_cast; linarith
  refine ((integrable_br hs).const_mul C).mono'
    (continuous_ft (hi [] (Nat.zero_le _))).aestronglyMeasurable (.of_forall fun ξ => ?_)
  simpa only [Real.rpow_neg (br_pos _).le, Real.rpow_natCast] using hdec ξ

-- begin internal

private lemma pds_int {n : ℕ} (hf : ContDiff ℝ n f) (hc : HasCompactSupport f)
    (w : List (Fin d)) (hw : w.length ≤ n) : Integrable (pds w f) :=
  (CBd.continuous_pds hf hw).integrable_of_hasCompactSupport (CBd.compact_pds hc w)

-- end internal

theorem norm_ft_decay_compact {n : ℕ} (hf : ContDiff ℝ n f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ, ‖ft f ξ‖ ≤ C * (br ξ ^ n)⁻¹ := /-impl-/
  norm_ft_decay_of_integrable hf (pds_int hf hc)

theorem integrable_ft_compact (hf : ContDiff ℝ (d+1 : ℕ) f)
    (hc : HasCompactSupport f) : Integrable (ft f) := /-impl-/
  integrable_ft hf (pds_int hf hc)

theorem integrable_ift_compact (hf : ContDiff ℝ (d+1 : ℕ) f)
    (hc : HasCompactSupport f) : Integrable (ift f) := /-impl-/
  integrable_ift_iff.mpr (integrable_ft_compact hf hc)

/-! Derivatives on the output, by differentiation under the integral sign. -/

-- begin internal

private theorem ft_jet {n : ℕ} (hf : Integrable fun x => br x ^ n • f x) (ξ : X d) :
    IntJet n volume (fun ξ x => wave (-ξ) x * f x) ξ := by
  have hm : AEStronglyMeasurable f volume := by
    have h (x : X d) : br x ^ n ≠ 0 := by positivity
    exact (((continuous_br.pow n).inv₀ h).aestronglyMeasurable.smul hf.1).congr
      (.of_forall fun x => inv_smul_smul₀ (h x) _)
  simp_rw [wave_comm (-_) _, wave_neg]
  apply intJet_dominated univ_mem
  · exact fun _ _ => (continuous_wave continuous_id.neg continuous_const).aestronglyMeasurable.mul hm
  · exact .of_forall fun x _ _ => ((contDiff_wave_right (-x)).mul contDiff_const).contDiffAt
  · intro w hw
    refine ⟨_, hf.norm, .of_forall fun x ξ _ => ?_⟩
    rw [pds_wave_mul, norm_mul, norm_mul, norm_wave, one_mul, norm_smul,
      Real.norm_of_nonneg (pow_nonneg (br_pos x).le n)]
    refine mul_le_mul_of_nonneg_right ((norm_pdsSymbol_br ..).trans ?_) (norm_nonneg _)
    rw [br_neg]
    exact pow_le_pow_right₀ (one_le_br x) (by exact_mod_cast hw)

-- end internal

theorem contDiff_ft {n : ℕ} (hf : Integrable fun x => br x ^ n • f x) :
    ContDiff ℝ n (ft f) := /-impl-/
  contDiff_iff_contDiffAt.mpr fun ξ => (ft_jet hf ξ).reg

theorem pds_ft (w : List (Fin d)) (hf : Integrable fun x => br x ^ w.length • f x) :
    pds w (ft f) = ft (fun x => (w.map fun i => -Complex.I * x i).prod * f x) := /-impl-/ by
  funext ξ
  unfold ft
  rw [(ft_jet hf ξ).pds w le_rfl]
  simp_rw [wave_comm (-_) _, wave_neg, pds_wave_mul, pdsSymbol_neg]

theorem pd_ft (i : Fin d) (hf : Integrable fun x => br x • f x) :
    pd i (ft f) = ft (fun x => -Complex.I * x i * f x) := /-impl-/ by
  simpa [pds_cons] using pds_ft (f := f) [i] (by simpa)

theorem contDiff_ift {n : ℕ} (hf : Integrable fun ξ => br ξ ^ n • f ξ) :
    ContDiff ℝ n (ift f) := /-impl-/ by
  rw [funext (ift_eq f)]
  exact (contDiff_const (c := cvol d)).smul ((contDiff_ft hf).comp contDiff_neg)

theorem pds_ift (w : List (Fin d)) (hf : Integrable fun ξ => br ξ ^ w.length • f ξ) :
    pds w (ift f) = ift (fun ξ => (w.map fun i => Complex.I * ξ i).prod * f ξ) := /-impl-/ by
  have he (g : X d → ℂ) : ift g = ft (fun x => cvol d • g (-x)) := by
    rw [ft_smul, ft_reflect]; funext x; exact ift_eq ..
  have hi : Integrable fun x => br x ^ w.length • (cvol d • f (-x)) := by
    simp_rw [smul_comm _ (cvol d)]
    simpa only [br_neg] using! (hf.comp_neg.smul (cvol d))
  rw [he, he, pds_ft w hi]
  simp [mul_left_comm]

theorem pd_ift (i : Fin d) (hf : Integrable fun ξ => br ξ • f ξ) :
    pd i (ift f) = ift (fun ξ => Complex.I * ξ i * f ξ) := /-impl-/ by
  simpa [pds_cons] using pds_ift (f := f) [i] (by simpa)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
