module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Data.Set.Finite.List

/-!
# Euclidean Fourier transform

Our convention uses angular frequencies and the full normalization factor
`(2π)⁻ⁿ` on the inverse transform. API for `Micro.ft`, `Micro.ift`
for arbitrary Banach-valued functions: inversion, algebra, decay, moments.

* `ift_ft`, `ft_ift`: inversion at a point of continuity if f and FT integrable.
* `ft_convolution`, `ft_bilin`, `ft_bilin_ift`: convolution identities with
  bilinear products.
* `contDiff_ft`, `contDiff_ift`: smoothness from compact support; `pds_ft`,
  `pds_ift`.
* `ft_pd`, `ft_pds`, `ift_pds`: integration by parts.
* `norm_ft_decay`, `norm_ift_decay`: quantitative decay from derivative
  bounds through order k and support bound; arbitrary derivative scale.
  Also L¹ variants.
* `integrable_ft`, `integrable_ift`: integrability from more than d
  derivatives and compact support. `ift_ft_of_compact`, `ft_ift_of_compact`.
* `ft_freqMon_ift`, `ift_freqMon_ft`: moment formulas.
* `integral_norm_sq_ft`, `integrable_norm_sq_ft`: Parseval in the compact
  continuous scalar case.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section
noncomputable section

open Complex MeasureTheory Set Filter Topology
open scoped ContDiff FastInstances FastInstances.Normed

variable {ι : Type} [Fintype ι]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {f g : (ι → ℝ) → E}

local notation "d" => Fintype.card ι
local notation "τ" => 2 * Real.pi
local notation "T" => ((τ)^d)⁻¹

private theorem tau_pos : 0 < τ := by positivity
private theorem one_tau : 1 ≤ τ := by linarith [Real.two_le_pi]
private theorem T_pos : 0 < T := by positivity
private theorem T_one : T ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_tau)

/-! ## Basics -/

theorem ift_eq_ft (f : (ι → ℝ) → E) (x) : ift f x = T • ft f (-x) := by
  simp only [ift, ft, neg_dotProduct, neg_neg, dotProduct_comm _ x]

theorem integrable_ft_integrand (hf : Integrable f) (ξ) :
    Integrable fun x => cis (-(ξ ⬝ᵥ x)) • f x := by
  apply hf.mono
  · exact ((continuous_cis.comp (continuous_const.dotProduct continuous_id).neg)
      |>.aestronglyMeasurable).smul hf.1
  · exact .of_forall fun x => by simp [norm_smul]

theorem integrable_ift_integrand (hf : Integrable f) (x) :
    Integrable fun ξ => cis (ξ ⬝ᵥ x) • f ξ := by
  simpa only [neg_dotProduct, neg_neg, dotProduct_comm x] using integrable_ft_integrand hf (-x)

theorem norm_ft_le (f : (ι → ℝ) → E) (ξ) :
    ‖ft f ξ‖ ≤ ∫ x, ‖f x‖ := by
  unfold ft
  exact (norm_integral_le_integral_norm _).trans_eq (by simp [norm_smul])

theorem norm_ift_le_ft (f : (ι → ℝ) → E) (x) :
    ‖ift f x‖ ≤ ‖ft f (-x)‖ := by
  rw [ift_eq_ft, norm_smul, Real.norm_of_nonneg T_pos.le]
  exact mul_le_of_le_one_left (norm_nonneg _) T_one

theorem norm_ift_le (f : (ι → ℝ) → E) (x) :
    ‖ift f x‖ ≤ ∫ ξ, ‖f ξ‖ :=
  (norm_ift_le_ft f x).trans (norm_ft_le ..)

theorem continuous_ft (hf : Integrable f) : Continuous (ft f) := by
  refine continuous_of_dominated (fun ξ => (integrable_ft_integrand hf ξ).1)
    (fun ξ => .of_forall fun x => by simp [norm_smul]) hf.norm (.of_forall fun x => ?_)
  exact (continuous_cis.comp (continuous_id.dotProduct continuous_const).neg).smul
    continuous_const

theorem continuous_ift (hf : Integrable f) : Continuous (ift f) := by
  simp_rw [show ift f = _ from funext (ift_eq_ft f)]
  exact continuous_const.smul ((continuous_ft hf).comp continuous_neg)

theorem ft_add (hf : Integrable f) (hg : Integrable g) (ξ) :
    ft (fun x => f x + g x) ξ = ft f ξ + ft g ξ := by
  simp_rw [ft, smul_add]
  exact integral_add (integrable_ft_integrand hf ξ) (integrable_ft_integrand hg ξ)

theorem ift_add (hf : Integrable f) (hg : Integrable g) (x) :
    ift (fun ξ => f ξ + g ξ) x = ift f x + ift g x := by
  simp only [ift_eq_ft, ft_add hf hg, smul_add]

theorem ft_sub (hf : Integrable f) (hg : Integrable g) (ξ) :
    ft (fun x => f x - g x) ξ = ft f ξ - ft g ξ := by
  simp_rw [ft, smul_sub]
  exact integral_sub (integrable_ft_integrand hf ξ) (integrable_ft_integrand hg ξ)

theorem ift_sub (hf : Integrable f) (hg : Integrable g) (x) :
    ift (fun ξ => f ξ - g ξ) x = ift f x - ift g x := by
  simp only [ift_eq_ft, ft_sub hf hg, smul_sub]

theorem ft_sum {α : Type*} {s : Finset α} {f : α → (ι → ℝ) → E}
    (hf : ∀ i ∈ s, Integrable (f i)) (ξ) :
    ft (fun x => ∑ i ∈ s, f i x) ξ = ∑ i ∈ s, ft (f i) ξ := by
  simp_rw [ft, Finset.smul_sum]
  exact integral_finsetSum _ fun i hi => integrable_ft_integrand (hf i hi) ξ

theorem ift_sum {α : Type*} {s : Finset α} {f : α → (ι → ℝ) → E}
    (hf : ∀ i ∈ s, Integrable (f i)) (x) :
    ift (fun ξ => ∑ i ∈ s, f i ξ) x = ∑ i ∈ s, ift (f i) x := by
  simp only [ift_eq_ft, ft_sum hf, Finset.smul_sum]

theorem ft_smul (c : ℂ) (f : (ι → ℝ) → E) (ξ) :
    ft (fun x => c • f x) ξ = c • ft f ξ := by
  simp_rw [ft, smul_comm _ c, integral_smul]

theorem ift_smul (c : ℂ) (f : (ι → ℝ) → E) (x) :
    ift (fun ξ => c • f ξ) x = c • ift f x := by
  simp only [ift_eq_ft, ft_smul, smul_comm _ c]

theorem ft_real_smul (c : ℝ) (f : (ι → ℝ) → E) (ξ) :
    ft (fun x => c • f x) ξ = c • ft f ξ := by
  simp_rw [ft, smul_comm _ c, integral_smul]

theorem ift_real_smul (c : ℝ) (f : (ι → ℝ) → E) (x) :
    ift (fun ξ => c • f ξ) x = c • ift f x := by
  simp only [ift_eq_ft, ft_real_smul, smul_comm _ c]

theorem ft_clm [CompleteSpace E] [CompleteSpace F] (L : E →L[ℂ] F)
    (hf : Integrable f) (ξ) : ft (fun x => L (f x)) ξ = L (ft f ξ) := by
  unfold ft
  rw [← L.integral_comp_comm (integrable_ft_integrand hf ξ)]
  simp only [map_smul]

theorem ift_clm [CompleteSpace E] [CompleteSpace F] (L : E →L[ℂ] F)
    (hf : Integrable f) (x) : ift (fun ξ => L (f ξ)) x = L (ift f x) := by
  rw [ift_eq_ft, ift_eq_ft, ft_clm L hf, L.map_smul_of_tower]

theorem ft_comp_neg (f : (ι → ℝ) → E) (ξ) :
    ft (fun x => f (-x)) ξ = ft f (-ξ) := by
  rw [ft, ← integral_neg_eq_self]
  simp only [ft, neg_dotProduct, dotProduct_neg, neg_neg]

theorem ift_comp_neg (f : (ι → ℝ) → E) (x) :
    ift (fun ξ => f (-ξ)) x = ift f (-x) := by
  rw [ift_eq_ft, ift_eq_ft, ft_comp_neg]

theorem ft_comp_add (f : (ι → ℝ) → E) (y ξ) :
    ft (fun x => f (x + y)) ξ = cis (ξ ⬝ᵥ y) • ft f ξ := by
  unfold ft
  rw [← integral_add_right_eq_self _ (-y), ← integral_smul]
  congr 1
  funext x
  beta_reduce
  rw [dotProduct_add, dotProduct_neg, neg_add_rev, neg_neg, cis_add,
    mul_smul, neg_add_cancel_right]

theorem ift_comp_add (f : (ι → ℝ) → E) (η x) :
    ift (fun ξ => f (ξ + η)) x = cis (-(η ⬝ᵥ x)) • ift f x := by
  rw [ift_eq_ft, ift_eq_ft, ft_comp_add, neg_dotProduct, dotProduct_comm x, smul_comm]

theorem ft_cis_smul (f : (ι → ℝ) → E) (η ξ) :
    ft (fun x => cis (η ⬝ᵥ x) • f x) ξ = ft f (ξ - η) := by
  unfold ft
  simp only [add_dotProduct, neg_dotProduct, neg_add, sub_eq_add_neg, neg_neg, cis_add, mul_smul]

theorem ift_cis_smul (f : (ι → ℝ) → E) (y x) :
    ift (fun ξ => cis (ξ ⬝ᵥ y) • f ξ) x = ift f (x + y) := by
  simp only [ift, dotProduct_add, cis_add, mul_smul]

theorem ft_comp_smul (f : (ι → ℝ) → E) {r : ℝ} (hr : 0 < r) (ξ) :
    ft (fun x => f (r • x)) ξ = (r^d)⁻¹ • ft f (r⁻¹ • ξ) := by
  have h := Measure.integral_comp_smul volume (fun x => cis (-((r⁻¹ • ξ) ⬝ᵥ x)) • f x) r
  rw [Module.finrank_fintype_fun_eq_card, abs_of_pos (by positivity)] at h
  simpa only [ft, smul_dotProduct, dotProduct_smul, smul_inv_smul₀ hr.ne'] using h

theorem ift_comp_smul (f : (ι → ℝ) → E) {r : ℝ} (hr : 0 < r) (x) :
    ift (fun ξ => f (r • ξ)) x = (r^d)⁻¹ • ift f (r⁻¹ • x) := by
  rw [ift_eq_ft, ift_eq_ft, ft_comp_smul f hr, smul_neg, smul_comm]

/-! ## Fourier inversion -/

section
open scoped FourierTransform
open WithLp

private theorem to_fourier (f : (ι → ℝ) → E) :
    𝓕 (f ∘ (@ofLp 2 _)) = (fun ξ => ft f (τ • ξ)) ∘ ofLp := by
  funext w
  rw [Real.fourier_eq', Function.comp_apply]
  simp only [Function.comp_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    neg_mul, mul_comm _ I]
  simp_rw [ft, smul_dotProduct]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).integral_comp'
    (fun x => cis (-(τ • (w.ofLp ⬝ᵥ x))) • f x)

theorem ift_ft [CompleteSpace E] (hf : Integrable f) (hF : Integrable (ft f))
    {x} (hx : ContinuousAt f x) : ift (ft f) x = f x := by
  have hi : Integrable (f ∘ (@ofLp 2 _)) :=
    ((PiLp.volume_preserving_ofLp ι).integrable_comp hf.1).2 hf
  have hF' : Integrable (𝓕 (f ∘ (@ofLp 2 _))) := by
    rw [to_fourier]
    have h := hF.comp_smul tau_pos.ne'
    exact ((PiLp.volume_preserving_ofLp ι).integrable_comp h.1).2 h
  have hx' : ContinuousAt (f ∘ ofLp) (toLp 2 x) := by
    apply ContinuousAt.comp _ (PiLp.continuous_ofLp ..).continuousAt
    exact hx
  have h := hi.fourierInv_fourier_eq hF' hx'
  rw [Real.fourierInv_eq_fourier_neg, to_fourier, to_fourier, Function.comp_apply] at h
  change ft (fun ξ => ft f (τ • ξ)) (τ • -x) = f x at h
  rw [ft_comp_smul _ tau_pos, inv_smul_smul₀ tau_pos.ne'] at h
  exact (ift_eq_ft ..).trans h

end

theorem integrable_ift_iff : Integrable (ift f) ↔ Integrable (ft f) := by
  constructor
  · intro h
    have h' : Integrable (fun x => T⁻¹ • ift f (-x)) := h.comp_neg.smul _
    simpa only [ift_eq_ft, neg_neg, inv_smul_smul₀ T_pos.ne'] using h'
  · intro h
    rw [show ift f = _ from funext (ift_eq_ft f)]
    exact h.comp_neg.smul _

theorem ft_ift [CompleteSpace E] (hf : Integrable f) (hF : Integrable (ift f))
    {ξ} (hξ : ContinuousAt f ξ) : ft (ift f) ξ = f ξ := by
  rw [show ift f = _ from funext (ift_eq_ft f),
    ft_real_smul, ft_comp_neg, ← ift_eq_ft]
  exact ift_ft hf (integrable_ift_iff.1 hF) hξ

section
variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
  (M : E →L[ℂ] F →L[ℂ] G) {g : (ι → ℝ) → F}

theorem ft_bilin_ift (hf : Integrable f) (hg : Integrable g) (ξ) :
    ft (fun x => M (ift f x) (g x)) ξ = T • ∫ η, M (f η) (ft g (ξ - η)) := by
  let H η x := M (f η) (cis (-((ξ - η) ⬝ᵥ x)) • g x)
  have hHi : Integrable (Function.uncurry H) (volume.prod volume) := by
    apply ((hf.norm.const_mul ‖M‖).mul_prod hg.norm).mono'
    · have m : AEStronglyMeasurable (fun p => cis (-((ξ - p.1) ⬝ᵥ p.2)))
          (volume.prod volume) :=
        (continuous_cis.comp (((continuous_const.sub continuous_fst)
          |>.dotProduct continuous_snd).neg)).aestronglyMeasurable
      exact without_expected_type M.continuous₂.comp_aestronglyMeasurable
        (hf.1.comp_fst.prodMk (m.smul hg.1.comp_snd))
    · refine .of_forall fun ⟨η, x⟩ => ?_
      simpa only [norm_smul, norm_cis, one_mul] using!
        M.le_opNorm₂ (f η) (cis (-((ξ - η) ⬝ᵥ x)) • g x)
  symm
  have h1 (η) : M (f η) (ft g (ξ - η)) = ∫ x, H η x :=
    ((M _).integral_comp_comm (integrable_ft_integrand hg (ξ - η))).symm
  simp_rw [h1]
  rw [integral_integral_swap hHi, ← integral_smul]
  unfold ft
  congr 1
  funext x
  have h2 (η) : H η x =
      cis (-(ξ ⬝ᵥ x)) • M.flip (g x) (cis (η ⬝ᵥ x) • f η) := by
    simp only [H, sub_eq_add_neg, add_dotProduct, neg_dotProduct, neg_add, neg_neg,
      cis_add, map_smul, mul_smul, ContinuousLinearMap.flip_apply]
  simp_rw [h2]
  rw [integral_smul, (M.flip _).integral_comp_comm (integrable_ift_integrand hf x),
    smul_comm, ← (M.flip _).map_smul_of_tower]
  rfl

theorem ft_bilin (hf : Integrable f) (hc : Continuous f) (hF : Integrable (ft f))
    (hg : Integrable g) (ξ) :
    ft (fun x => M (f x) (g x)) ξ = T • ∫ η, M (ft f η) (ft g (ξ - η)) := by
  rw [← ft_bilin_ift M hF hg]
  simp_rw [ift_ft hf hF hc.continuousAt]

theorem ft_convolution (hf : Integrable f) (hg : Integrable g) (ξ) :
    ft (fun x => ∫ y, M (f y) (g (x - y))) ξ = M (ft f ξ) (ft g ξ) := by
  unfold ft
  rw [← integral_convolution M (integrable_ft_integrand hf ξ) (integrable_ft_integrand hg ξ)]
  congr 1
  funext x
  rw [convolution_def, ← integral_smul]
  congr 1
  funext y
  rw [map_smul, map_smul, smul_apply, smul_smul, ← cis_add,
    ← neg_add, ← dotProduct_add, sub_add_cancel]

end

/-! ## Differentiating the transform -/

section
open VectorFourier

private def pairing : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
  (τ)⁻¹ • (LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ))
    |>.toContinuousLinearMap

private theorem to_vector (f : (ι → ℝ) → E) :
    ft f = fourierIntegral Real.fourierChar volume pairing.toLinearMap₁₂ f := by
  funext ξ
  rw [ft, Real.vector_fourierIntegral_eq_integral_exp_smul]
  congr 1
  funext x
  change _ = exp (↑(-2 * Real.pi * ((τ)⁻¹ * (x ⬝ᵥ ξ))) * I) • _
  rw [neg_mul, neg_mul, mul_inv_cancel_left₀ tau_pos.ne', dotProduct_comm x, mul_comm _ I]
  rfl

theorem contDiff_ft_of_integrable {N : ℕ∞}
    (h : ∀ n : ℕ, n ≤ N → Integrable (fun x => ‖x‖ ^ n * ‖f x‖)) :
    ContDiff ℝ N (ft f) := by
  rw [to_vector]
  exact contDiff_fourierIntegral _ h

theorem contDiff_ft (hc : Continuous f) (hs : HasCompactSupport f) :
    ContDiff ℝ ∞ (ft f) := by
  refine contDiff_ft_of_integrable fun n _ => ?_
  exact ((continuous_norm.pow _).mul hc.norm).integrable_of_hasCompactSupport
    (hs.norm.mul_left)

theorem contDiff_ift (hc : Continuous f) (hs : HasCompactSupport f) :
    ContDiff ℝ ∞ (ift f) := by
  rw [show ift f = _ from funext (ift_eq_ft f)]
  exact contDiff_const.smul ((contDiff_ft hc hs).comp contDiff_id.neg)

theorem pd_ft_of_integrable [DecidableEq ι] (hf : Integrable f)
    (h : Integrable (fun x => ‖x‖ * ‖f x‖)) (i : ι) :
    pd i (ft f) = ft (fun x => (-I * x i) • f x) := by
  have hi : Integrable (fourierSMulRight pairing f) :=
    (h.const_mul (τ * ‖@pairing ι _‖)).mono' hf.1.fourierSMulRight
      (.of_forall fun x => (norm_fourierSMulRight_le _ _ _).trans_eq (mul_assoc ..))
  funext ξ
  rw [pd, to_vector, fderiv_fourierIntegral _ hf h,
    Real.fourierIntegral_continuousLinearMap_apply' hi, ← to_vector]
  refine congrArg (fun g => ft g ξ) (funext fun x => ?_)
  rw [fourierSMulRight_apply]
  have p : pairing x (Pi.single i 1) = (τ)⁻¹ * x i := by
    change _ * (x ⬝ᵥ Pi.single i 1) = _
    rw [dotProduct_single, mul_one]
  rw [p, ← Complex.coe_smul, smul_smul, ofReal_mul, ofReal_inv, ofReal_mul, ofReal_ofNat]
  have ht : (2 : ℂ) * Real.pi ≠ 0 := by exact_mod_cast tau_pos.ne'
  rw [mul_comm (2 * (Real.pi : ℂ)) I, ← neg_mul, mul_assoc _ (2 * (Real.pi : ℂ)),
    mul_inv_cancel_left₀ ht]

end

/-- Frequency derivative multipliers. Usually `z` is ±i. -/
def freqMon (z : ℂ) (l : List ι) (ξ : ι → ℝ) : ℂ :=
  (l.map fun i => z * ξ i).prod

omit [Fintype ι] in
@[simp]
theorem freqMon_nil (z : ℂ) (ξ : ι → ℝ) : freqMon z [] ξ = 1 := rfl

omit [Fintype ι] in
theorem freqMon_cons (z : ℂ) (i : ι) (l : List ι) (ξ) :
    freqMon z (i :: l) ξ = z * ξ i * freqMon z l ξ := rfl

omit [Fintype ι] in
theorem freqMon_neg (z : ℂ) (l : List ι) (ξ) :
    freqMon z l (-ξ) = freqMon (-z) l ξ := by
  simp only [freqMon, Pi.neg_apply, ofReal_neg, neg_mul, mul_neg]

omit [Fintype ι] in
theorem continuous_freqMon (z : ℂ) (l : List ι) : Continuous (freqMon z l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih => exact (continuous_const.mul (continuous_ofReal.comp (continuous_apply i))).mul ih

section
open SmoothBranching.Extensions
variable [DecidableEq ι]

theorem pd_ift_of_integrable (hf : Integrable f)
    (h : Integrable (fun x => ‖x‖ * ‖f x‖)) (i : ι) :
    pd i (ift f) = ift (fun ξ => (I * ξ i) • f ξ) := by
  have heq : ift f = fun x => T • ft (fun ξ => f (-ξ)) x := by
    funext x; rw [ift_eq_ft, ft_comp_neg]
  funext x
  rw [heq, pd_fun_const_smul,
    pd_ft_of_integrable hf.comp_neg (by simpa only [norm_neg] using h.comp_neg),
    ift_eq_ft, ← ft_comp_neg]
  simp only [Pi.neg_apply, ofReal_neg, neg_mul, mul_neg]

theorem pd_ft (hc : Continuous f) (hs : HasCompactSupport f) (i : ι) :
    pd i (ft f) = ft (fun x => (-I * x i) • f x) :=
  pd_ft_of_integrable (hc.integrable_of_hasCompactSupport hs)
    ((continuous_norm.mul hc.norm).integrable_of_hasCompactSupport hs.norm.mul_left) i

theorem pds_ft (hc : Continuous f) (hs : HasCompactSupport f) (l : List ι) :
    pds l (ft f) = ft (fun x => freqMon (-I) l x • f x) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [pds_cons, ih, pd_ft]
    · simp only [freqMon_cons, smul_smul]
    · exact (continuous_freqMon _ _).smul hc
    · exact hs.smul_left

theorem pd_ift (hc : Continuous f) (hs : HasCompactSupport f) (i : ι) :
    pd i (ift f) = ift (fun x => (I * x i) • f x) :=
  pd_ift_of_integrable (hc.integrable_of_hasCompactSupport hs)
    ((continuous_norm.mul hc.norm).integrable_of_hasCompactSupport hs.norm.mul_left) i

theorem pds_ift (hc : Continuous f) (hs : HasCompactSupport f) (l : List ι) :
    pds l (ift f) = ift (fun x => freqMon I l x • f x) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [pds_cons, ih, pd_ift]
    · simp only [freqMon_cons, smul_smul]
    · exact (continuous_freqMon _ _).smul hc
    · exact hs.smul_left

/-! ## Integration by parts -/

theorem ft_pd (hd : Differentiable ℝ f) (hf : Integrable f)
    {i : ι} (hi : Integrable (pd i f)) (ξ) :
    ft (pd i f) ξ = (I * ξ i) • ft f ξ := by
  let g x := cis (-(ξ ⬝ᵥ x))
  have hg : Differentiable ℝ g :=
    ((contDiff_cis (k := 1)).differentiable one_ne_zero).comp (by unfold dotProduct; fun_prop)
  have dg (x) : fderiv ℝ g x (Pi.single i 1) = -(I * ξ i) * g x := by
    simpa only [pd, neg_dotProduct, Pi.neg_apply, ofReal_neg, mul_neg] using! pd_cis_dot i (-ξ) x
  have h₁ : Integrable fun x => g x • f x := integrable_ft_integrand hf ξ
  have h₂ : Integrable fun x => fderiv ℝ g x (Pi.single i 1) • f x := by
    simp_rw [dg, mul_smul (-(I * ξ i))]
    exact h₁.smul (-(I * ξ i))
  refine (integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable h₂
    (integrable_ft_integrand hi ξ) h₁ (fun x _ => hg x) (fun x _ => hd x)).trans ?_
  simp_rw [dg, mul_smul (-(I * ξ i)), integral_smul, neg_smul, neg_neg]
  rfl

section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : (ι → ℝ) → X}

omit [Fintype ι] in
theorem tsupport_pds (l : List ι) :
    tsupport (pds l f) ⊆ tsupport f := by
  induction l with
  | nil => exact Subset.rfl
  | cons i l ih =>
    refine Subset.trans ?_ ((tsupport_fderiv_subset ℝ).trans ih)
    apply closure_mono
    intro x hx h
    apply hx
    rw [pds_cons, pd, h]
    rfl

omit [Fintype ι] in
theorem hasCompactSupport_pds (hs : HasCompactSupport f) (l : List ι) :
    HasCompactSupport (pds l f) :=
  IsCompact.of_isClosed_subset hs (isClosed_tsupport _) (tsupport_pds l)

theorem integrable_pds {k : ℕ} (hc : ContDiff ℝ k f) (hs : HasCompactSupport f)
    (l : List ι) (hl : l.length ≤ k) : Integrable (pds l f) :=
  (hc.pds l (m := 0) (by rw [zero_add]; exact_mod_cast hl)).continuous
    |>.integrable_of_hasCompactSupport (hasCompactSupport_pds hs l)

end

variable {k : ℕ}

theorem ft_pds_of_integrable (hc : ContDiff ℝ k f)
    (hi : ∀ l : List ι, l.length ≤ k → Integrable (pds l f))
    (l : List ι) (hl : l.length ≤ k) (ξ) :
    ft (pds l f) ξ = freqMon I l ξ • ft f ξ := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hl' : l.length + 1 ≤ k := hl
    have hd := (hc.pds l (m := 1) (by rw [add_comm]; exact_mod_cast hl')).differentiable one_ne_zero
    rw [pds_cons, ft_pd hd (hi l (by omega)) (hi _ hl), ih (by omega), smul_smul, freqMon_cons]

theorem ft_pds (hc : ContDiff ℝ k f) (hs : HasCompactSupport f)
    (l : List ι) (hl : l.length ≤ k) (ξ) :
    ft (pds l f) ξ = freqMon I l ξ • ft f ξ :=
  ft_pds_of_integrable hc (integrable_pds hc hs) _ hl _

theorem ift_pds (hc : ContDiff ℝ k f) (hs : HasCompactSupport f)
    (l : List ι) (hl : l.length ≤ k) (x) :
    ift (pds l f) x = freqMon (-I) l x • ift f x := by
  rw [ift_eq_ft, ft_pds hc hs _ hl, freqMon_neg, smul_comm, ← ift_eq_ft]

/-! ## Decay -/

variable {R r B : ℝ}

theorem norm_ft_decay_of_integrable (hr : 0 < r) (hc : ContDiff ℝ k f)
    (hi : ∀ l : List ι, l.length ≤ k → Integrable (pds l f))
    (hb : ∀ l : List ι, l.length ≤ k → ∫ x, ‖pds l f x‖ ≤ B * r⁻¹ ^ l.length)
    (ξ) :
    ‖ft f ξ‖ * brk (r • ξ) ^ k ≤ (1 + d) ^ k * B := by
  have h : brk (r • ξ) ≤ (1 + d) * max 1 ‖r • ξ‖ := by
    refine (brk_le _).trans ?_
    rw [add_mul, one_mul]
    exact add_le_add (le_max_left ..) (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (brk_pos _).le h k) (norm_nonneg _))
  rw [mul_pow, ← mul_assoc, mul_comm ‖_‖, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_or_gt ‖r • ξ‖ 1 with h' | h'
  · rw [max_eq_left h', one_pow, mul_one]
    exact (norm_ft_le ..).trans (by simpa using hb [] (Nat.zero_le _))
  have q := lt_irrefl ‖r • ξ‖
  rw [pi_norm_lt_iff (one_pos.trans h')] at q
  obtain ⟨i, hi'⟩ := not_forall.mp q
  rw [max_eq_right h'.le, le_antisymm (not_lt.mp hi') (norm_le_pi_norm _ i)]
  let l := List.replicate k i
  have hl : l.length = k := List.length_replicate ..
  have h₁ := (norm_ft_le (pds l f) ξ).trans (hb l hl.le)
  rw [ft_pds_of_integrable hc hi l hl.le, norm_smul, hl] at h₁
  have hmon : ‖freqMon I l ξ‖ = ‖ξ i‖ ^ k := by
    simp [freqMon, l]
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hr.le, mul_pow, ← hmon,
    mul_comm ‖ft f ξ‖, mul_assoc]
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans
  rw [mul_comm B, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]

omit [DecidableEq ι] [NormedSpace ℂ E] in
theorem integral_norm_le_closedBall {x : ι → ℝ} (hR : 0 ≤ R)
    (hs : tsupport f ⊆ Metric.closedBall x R) (hb : ∀ y, ‖f y‖ ≤ B) :
    ∫ y, ‖f y‖ ≤ B * (2 * R) ^ d := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall x R)]
  · have : IsFiniteMeasure (volume.restrict (Metric.closedBall x R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
    refine (integral_mono_of_nonneg (.of_forall fun y => norm_nonneg (f y))
      (integrable_const B) (.of_forall hb)).trans ?_
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_pi_closedBall _ hR,
      ENNReal.toReal_ofReal (by positivity), mul_comm]
  · intro y hy
    rw [image_eq_zero_of_notMem_tsupport (mt (@hs y) hy), norm_zero]

theorem norm_ft_decay {x : ι → ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hc : ContDiff ℝ k f) (hs : tsupport f ⊆ Metric.closedBall x R)
    (hb : ∀ l : List ι, l.length ≤ k → ∀ y, ‖pds l f y‖ ≤ B * r⁻¹ ^ l.length)
    (ξ) :
    ‖ft f ξ‖ * brk (r • ξ) ^ k ≤ (1 + d) ^ k * B * (2 * R) ^ d := by
  have hs' : HasCompactSupport f :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  rw [mul_assoc]
  apply norm_ft_decay_of_integrable hr hc (integrable_pds hc hs')
  intro l hl
  rw [mul_right_comm]
  exact integral_norm_le_closedBall hR ((tsupport_pds l).trans hs) (hb l hl)

theorem norm_ift_decay {x : ι → ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hc : ContDiff ℝ k f) (hs : tsupport f ⊆ Metric.closedBall x R)
    (hb : ∀ l : List ι, l.length ≤ k → ∀ y, ‖pds l f y‖ ≤ B * r⁻¹ ^ l.length)
    (ξ) :
    ‖ift f ξ‖ * brk (r • ξ) ^ k ≤ (1 + d) ^ k * B * (2 * R) ^ d := by
  refine (mul_le_mul_of_nonneg_right (norm_ift_le_ft f ξ)
    (pow_nonneg (brk_pos _).le k)).trans ?_
  simpa only [smul_neg, brk_neg] using norm_ft_decay hr hR hc hs hb (-ξ)

theorem norm_ift_decay_of_integrable (hr : 0 < r) (hc : ContDiff ℝ k f)
    (hi : ∀ l : List ι, l.length ≤ k → Integrable (pds l f))
    (hb : ∀ l : List ι, l.length ≤ k → ∫ x, ‖pds l f x‖ ≤ B * r⁻¹ ^ l.length)
    (ξ) :
    ‖ift f ξ‖ * brk (r • ξ) ^ k ≤ (1 + d) ^ k * B := by
  refine (mul_le_mul_of_nonneg_right (norm_ift_le_ft f ξ)
    (pow_nonneg (brk_pos _).le k)).trans ?_
  simpa only [smul_neg, brk_neg] using norm_ft_decay_of_integrable hr hc hi hb (-ξ)

omit [DecidableEq ι] in
theorem integrable_brk_inv_pow (hk : d < k) :
    Integrable (fun x : ι → ℝ => (brk x ^ k)⁻¹) := by
  have h : -(k : ℝ) < -(d : ℝ) := neg_lt_neg (by exact_mod_cast hk)
  simpa only [Real.rpow_neg (brk_pos _).le, Real.rpow_natCast]
    using (integrable_brk (ι := ι) h)

theorem integrable_ft_of_integrable (hc : ContDiff ℝ k f)
    (hi : ∀ l : List ι, l.length ≤ k → Integrable (pds l f))
    (hk : d < k) : Integrable (ft f) := by
  obtain ⟨B, hB⟩ := ((List.finite_length_le ι k).image (fun l => ∫ x, ‖pds l f x‖)).bddAbove
  have hb (l : List ι) (hl : l.length ≤ k) : ∫ x, ‖pds l f x‖ ≤ B * 1⁻¹ ^ l.length := by
    rw [inv_one, one_pow, mul_one]
    exact hB ⟨l, hl, rfl⟩
  refine ((integrable_brk_inv_pow hk).const_mul ((1 + d)^k * B)).mono'
    (continuous_ft (hi [] (Nat.zero_le _))).aestronglyMeasurable
    (.of_forall fun ξ => ?_)
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (brk_pos _) _)]
  simpa only [one_smul] using norm_ft_decay_of_integrable one_pos hc hi hb ξ

omit [DecidableEq ι] in
theorem integrable_ft (hc : ContDiff ℝ k f) (hs : HasCompactSupport f) (hk : d < k) :
    Integrable (ft f) := by
  classical
  exact integrable_ft_of_integrable hc (integrable_pds hc hs) hk

omit [DecidableEq ι] in
theorem integrable_ift (hc : ContDiff ℝ k f) (hs : HasCompactSupport f) (hk : d < k) :
    Integrable (ift f) :=
  integrable_ift_iff.2 (integrable_ft hc hs hk)

omit [DecidableEq ι] in
theorem ift_ft_of_compact [CompleteSpace E]
    (hc : ContDiff ℝ k f) (hs : HasCompactSupport f) (hk : d < k) :
    ift (ft f) = f :=
  funext fun _ => ift_ft (hc.continuous.integrable_of_hasCompactSupport hs)
    (integrable_ft hc hs hk) hc.continuous.continuousAt

omit [DecidableEq ι] in
theorem ft_ift_of_compact [CompleteSpace E]
    (hc : ContDiff ℝ k f) (hs : HasCompactSupport f) (hk : d < k) :
    ft (ift f) = f :=
  funext fun _ => ft_ift (hc.continuous.integrable_of_hasCompactSupport hs)
    (integrable_ift hc hs hk) hc.continuous.continuousAt

/-! ## Moments -/

private theorem contDiff_pds_aux (hc : ContDiff ℝ k f)
    (l : List ι) (hl : l.length + d < k) :
    ContDiff ℝ (↑(d + 1 : ℕ)) (pds l f) :=
  hc.pds l (by exact_mod_cast (show d + 1 + l.length ≤ k by omega))

theorem integrable_freqMon_ft (hc : ContDiff ℝ k f) (hs : HasCompactSupport f)
    (l : List ι) (hl : l.length + d < k) :
    Integrable (fun x => freqMon I l x • ft f x) := by
  simp_rw [← ft_pds hc hs l (by omega)]
  exact integrable_ft (contDiff_pds_aux hc l hl) (hasCompactSupport_pds hs l) (Nat.lt_succ_self _)

theorem ift_freqMon_ft [CompleteSpace E]
    (hc : ContDiff ℝ k f) (hs : HasCompactSupport f)
    (l : List ι) (hl : l.length + d < k) :
    ift (fun x => freqMon I l x • ft f x) = pds l f := by
  simp_rw [← ft_pds hc hs l (by omega)]
  exact ift_ft_of_compact (contDiff_pds_aux hc l hl)
    (hasCompactSupport_pds hs l) (Nat.lt_succ_self _)

theorem integrable_freqMon_ift (hc : ContDiff ℝ k f) (hs : HasCompactSupport f)
    (l : List ι) (hl : l.length + d < k) :
    Integrable (fun x => freqMon (-I) l x • ift f x) := by
  simp_rw [← ift_pds hc hs l (by omega)]
  exact integrable_ift (contDiff_pds_aux hc l hl) (hasCompactSupport_pds hs l) (Nat.lt_succ_self _)

theorem ft_freqMon_ift [CompleteSpace E]
    (hc : ContDiff ℝ k f) (hs : HasCompactSupport f)
    (l : List ι) (hl : l.length + d < k) :
    ft (fun x => freqMon (-I) l x • ift f x) = pds l f := by
  simp_rw [← ift_pds hc hs l (by omega)]
  exact ft_ift_of_compact (contDiff_pds_aux hc l hl)
    (hasCompactSupport_pds hs l) (Nat.lt_succ_self _)

end

/-! ## Parseval -/

theorem integral_norm_ift_comp_smul (f : (ι → ℝ) → E) {r : ℝ} (hr : 0 < r) :
    ∫ x, ‖ift (fun ξ => f (r • ξ)) x‖ = ∫ x, ‖ift f x‖ := by
  simp_rw [ift_comp_smul f hr, norm_smul,
    Real.norm_of_nonneg (show 0 ≤ (r^d)⁻¹ by positivity),
    integral_const_mul]
  rw [Measure.integral_comp_smul volume (fun x => ‖ift f x‖), inv_pow, inv_inv,
    Module.finrank_fintype_fun_eq_card, abs_of_pos (by positivity), smul_eq_mul,
    inv_mul_cancel_left₀ (by positivity)]

variable {f : (ι → ℝ) → ℂ}

open scoped ComplexConjugate

private theorem positive_test {φ : (ι → ℝ) → ℝ} {B : ℝ} (hf : Integrable f)
    (hb : ∀ x, ‖f x‖ ≤ B)
    (hpos : ∀ ξ, (‖ft f ξ‖ : ℂ) = ft f ξ)
    (hφ : Integrable φ) (hi : Integrable (ift (fun x => (φ x : ℂ)))) :
    ∫ ξ, ‖ft f ξ‖ * φ ξ ≤ ((∫ x, ‖ift (fun y => (φ y : ℂ)) x‖) * B) / T := by
  let ψ x := (φ x : ℂ)
  rw [le_div_iff₀ T_pos, mul_comm]
  have hψ : Integrable ψ := hφ.ofReal
  have eq : ft (fun x => ift ψ x * f (-x)) 0 = T • (↑(∫ ξ, ‖ft f ξ‖ * φ ξ) : ℂ) := by
    refine (ft_bilin_ift (ContinuousLinearMap.mul ℂ ℂ) hψ hf.comp_neg 0).trans ?_
    simp only [zero_sub, ft_comp_neg, neg_neg, ← integral_complex_ofReal,
      ofReal_mul, hpos, ContinuousLinearMap.mul_apply', mul_comm (ft f _)]
    rfl
  refine le_trans ?_ ((norm_ft_le (fun x => ift ψ x * f (-x)) 0).trans ?_)
  · rw [eq, norm_smul, Real.norm_of_nonneg T_pos.le, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) T_pos.le
  · rw [← integral_mul_const]
    apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (hi.norm.mul_const _)
    exact .of_forall fun x => by
      beta_reduce
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

theorem integrable_ft_of_nonneg {B : ℝ} (hf : Integrable f)
    (hb : ∀ x, ‖f x‖ ≤ B)
    (hpos : ∀ ξ, (‖ft f ξ‖ : ℂ) = ft f ξ) :
    Integrable (ft f) := by
  have cover : AECover volume atTop (Metric.closedBall (0 : ι → ℝ)) :=
    ⟨.of_forall fun _ => eventually_ge_atTop _, fun _ => measurableSet_closedBall⟩
  let θ : ContDiffBump (0 : ι → ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let ψ x := (θ x : ℂ)
  have hci : ContDiff ℝ (↑(d + 1 : ℕ)) ψ :=
    ofRealCLM.contDiff.comp θ.contDiff
  have hsi : HasCompactSupport ψ := without_expected_type θ.hasCompactSupport.comp_left ofReal_zero
  have hii := integrable_ift hci hsi (Nat.lt_succ_self d)
  refine cover.integrable_of_integral_norm_bounded (((∫ x, ‖ift ψ x‖) * B) / T)
    (fun r => (continuous_ft hf).continuousOn.integrableOn_compact (isCompact_closedBall _ _)) ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hr' := inv_pos.mpr hr
  let φ (ξ : ι → ℝ) := θ (r⁻¹ • ξ)
  have hφ : Integrable φ :=
    (θ.continuous.integrable_of_hasCompactSupport θ.hasCompactSupport).comp_smul hr'.ne'
  have hm : Integrable fun ξ => ‖ft f ξ‖ * φ ξ :=
    hφ.bdd_mul (continuous_ft hf).norm.aestronglyMeasurable
      (c := ∫ x, ‖f x‖) (.of_forall fun ξ => by rw [norm_norm]; exact norm_ft_le f ξ)
  calc
    _ = ∫ ξ in Metric.closedBall 0 r, ‖ft f ξ‖ * φ ξ := by
      refine setIntegral_congr_fun measurableSet_closedBall fun ξ hξ => ?_
      have hh : φ ξ = 1 := by
        apply θ.one_of_mem_closedBall
        rw [Metric.mem_closedBall, dist_zero_right] at *
        rw [norm_smul, Real.norm_of_nonneg hr'.le]
        exact (mul_le_mul_of_nonneg_left hξ hr'.le).trans_eq (inv_mul_cancel₀ hr.ne')
      exact (by rw [hh, mul_one] : ‖ft f ξ‖ = _ * φ ξ)
    _ ≤ ∫ ξ, ‖ft f ξ‖ * φ ξ :=
      setIntegral_le_integral hm (.of_forall fun _ => mul_nonneg (norm_nonneg _) θ.nonneg)
    _ ≤ _ := by
      rw [← integral_norm_ift_comp_smul ψ hr']
      apply positive_test hf hb hpos hφ
      change Integrable (ift (fun ξ => ψ (r⁻¹ • ξ)))
      rw [funext (ift_comp_smul ψ hr')]
      exact (hii.comp_smul (inv_pos.mpr hr').ne').smul _

theorem ft_conj (f : (ι → ℝ) → ℂ) (ξ) :
    ft (fun x => conj (f x)) ξ = conj (ft f (-ξ)) := by
  simp only [ft, ← integral_conj, smul_eq_mul, map_mul, conj_cis, neg_dotProduct, neg_neg]

theorem parseval_ft {B : ℝ} (hc : Continuous f) (hi : Integrable f)
    (hb : ∀ x, ‖f x‖ ≤ B) :
    Integrable (fun ξ => ‖ft f ξ‖ ^ 2) ∧
    T * (∫ ξ, ‖ft f ξ‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  let g x := conj (f (-x))
  have hg : Integrable g := conjCLE.toContinuousLinearMap.integrable_comp hi.comp_neg
  have hgb (x) : ‖g x‖ ≤ B := (norm_conj _).trans_le (hb _)
  have bg : BddAbove (range (fun x => ‖g x‖)) := ⟨B, by rintro _ ⟨x,rfl⟩; exact hgb x⟩
  let a x := ∫ y, f y * g (x - y)
  let M := ContinuousLinearMap.mul ℂ ℂ
  have ha : Integrable a := hi.integrable_convolution M hg
  have hac : Continuous a :=
    bg.continuous_convolution_right_of_integrable M hi (hc.comp continuous_neg).star
  have hab (x) : ‖a x‖ ≤ ∫ y, ‖f y‖ * B := by
    refine norm_integral_le_of_norm_le (hi.norm.mul_const _) (.of_forall fun y => ?_)
    exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hgb _) (norm_nonneg _))
  have eq (ξ) : ft a ξ = (↑(‖ft f ξ‖ ^ 2) : ℂ) := by
    refine (ft_convolution M hi hg ξ).trans ?_
    change ft f ξ * ft (fun x => conj (f (-x))) ξ = _
    rw [ft_conj, ft_comp_neg, neg_neg, mul_conj', ofReal_pow]
  have n (ξ) : ‖ft a ξ‖ = ‖ft f ξ‖ ^ 2 := by
    rw [eq, norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hF := integrable_ft_of_nonneg ha hab (fun ξ => by rw [n, ← eq])
  refine ⟨by simpa only [n] using hF.norm, ?_⟩
  have h := ift_ft ha hF (hac.continuousAt (x := 0))
  simp only [ift, dotProduct_zero, cis_zero, one_smul, eq, integral_complex_ofReal,
    real_smul] at h
  apply ofReal_injective
  rw [ofReal_mul, h, ← integral_complex_ofReal]
  simp only [a, g, zero_sub, neg_neg, ofReal_pow, mul_conj']

theorem integrable_norm_sq_ft (hc : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun ξ => ‖ft f ξ‖ ^ 2) :=
  (parseval_ft hc (hc.integrable_of_hasCompactSupport hs)
    (hs.exists_bound_of_continuous hc).choose_spec).1

theorem integral_norm_sq_ft (hc : Continuous f) (hs : HasCompactSupport f) :
    T * (∫ ξ, ‖ft f ξ‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 :=
  (parseval_ft hc (hc.integrable_of_hasCompactSupport hs)
    (hs.exists_bound_of_continuous hc).choose_spec).2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
