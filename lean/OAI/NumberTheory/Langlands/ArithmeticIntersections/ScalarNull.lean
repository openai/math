module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ThetaDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SignedSpec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ThetaClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PairUnique
import OAI.Analysis.Langlands.LaplaceConvolution

/-!
# Scalar null functions

P1 wave:null. Vanishing follows directly from xi vanishing; include stability
under translation, reflection and finite (positive) measure convolution.
We also prove some general reflection properties of spectral pairs.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open _root_.MeasureTheory Complex Set
open scoped ComplexConjugate

variable {S : Set Nat.Primes} {a : ℝ} {b : Nat.Primes × ℕ+ → ℂ} {M : Measure ℝ} {r : ℝ → ℝ}


private lemma neg_emb : MeasurableEmbedding (fun x : ℝ => -x) :=
  (Homeomorph.neg ℝ).measurableEmbedding

lemma mem_support_map_neg (t : ℝ) :
    t ∈ (M.map (fun x => -x)).support ↔ -t ∈ M.support := by
  simp only [Measure.mem_support_iff_forall, neg_emb.map_apply]
  constructor
  · intro h U hU
    simpa [← preimage_comp, Function.comp_def] using h ((- ·) ⁻¹' U)
      (continuous_neg.continuousAt hU)
  · intro h U hU
    exact h _ (continuous_neg.continuousAt (by simpa))

lemma RepresentsKernel.reflect (h : RepresentsKernel S a b M r) :
    RepresentsKernel S a (fun i => conj (b i)) (M.map (fun x => -x)) (fun x => r (-x)) := by
  intro f hd hc
  have h' := h (fun x => f (-x)) (hd.comp (by fun_prop))
    (hc.comp_homeomorph (Homeomorph.neg ℝ))
  simp only [angFT_comp_neg, timeKernel_comp_neg] at h'
  rw [neg_emb.integral_map,
      ← integral_neg_eq_self (fun t => angFT f t * (r (-t) : ℂ))]
  simpa using h'

lemma IsSpectralPair.reflect (h : IsSpectralPair S a b M r) :
    IsSpectralPair S a (fun i => conj (b i)) (M.map (fun x => -x)) (fun x => r (-x)) where
  represents := h.represents.reflect
  smooth := h.smooth.comp (by fun_prop)
  log_bound := by
    obtain ⟨C,hC⟩ := h.log_bound
    exact ⟨C, fun t => by simpa using hC (-t)⟩
  growth := by
    obtain ⟨C,hC,e⟩ := h.growth
    refine ⟨C, hC, fun t => ?_⟩
    have eq : (- ·) ⁻¹' Icc (t-1) (t+1) = Icc (-t-1) (-t+1) := by
      ext; simp; constructor <;> intro q <;> constructor <;> linarith [q.1,q.2]
    rw [neg_emb.map_apply, eq]
    simpa using e (-t)
  discrete K hK := by
    refine ((h.discrete _ (hK.image continuous_neg)).image (- ·)).subset ?_
    rintro x ⟨hx,hx'⟩
    exact ⟨-x, ⟨mem_image_of_mem _ hx, (mem_support_map_neg x).mp hx'⟩, neg_neg x⟩

lemma ScalarSpectrum.symmetric (h : ScalarSpectrum S M) (hS : IsSparse S) :
    M.map (fun x => -x) = M := by
  have h' := h.to_pair hS
  have e := h'.reflect
  rw [show (fun i : Nat.Primes × ℕ+ => conj ((1 : Nat.Primes × ℕ+ → ℂ) i)) = 1 by ext; simp] at e
  exact (e.unique h').1

/-- Fourier vanishing on the support, for integrable signals. -/
structure NullOn (M : Measure ℝ) (f : ℝ → ℂ) : Prop where
  integrable : Integrable f
  zero : ∀ t ∈ M.support, angFT f t = 0

variable {f : ℝ → ℂ}

/-- P1 wave:null. Only the claimed factorization at the frequencies
themselves is needed; the hypotheses there require the integral to give
the continued values. -/
theorem ScalarSpectrum.null (h : ScalarSpectrum S M) (hi : Integrable f)
    (D : ℂ → ℂ) (he : ∀ t ∈ M.support,
      laplace f (I*t) = 2 * xi (1/2 + I*t) * D (I*t)) :
    NullOn M f := by
  let := thetaTheory
  refine ⟨hi, fun t ht => ?_⟩
  have hz := (ThetaTheory.zero_iff t).mpr (h.zeros t ht)
  rw [← laplace_I_mul, ThetaTheory.laplace_eq] at hz
  rw [← laplace_I_mul, he t ht, hz]
  ring

lemma NullOn.reflect (h : NullOn M f) (hs : M.map (fun x => -x) = M) :
    NullOn M (fun x => f (-x)) where
  integrable := h.integrable.comp_neg
  zero t ht := by rw [angFT_comp_neg, h.zero _ ((mem_support_map_neg _).mp (hs.symm ▸ ht))]

lemma NullOn.translate (h : NullOn M f) (y : ℝ) :
    NullOn M (fun x => f (x-y)) where
  integrable := h.integrable.comp_sub_right _
  zero t ht := by rw [angFT_comp_sub_right, h.zero t ht, smul_zero]

lemma NullOn.integral_mul (h : NullOn M f) {μ : Measure ℝ} [SFinite μ] {w : ℝ → ℂ}
    (hw : Integrable w μ) :
    NullOn M (fun x => ∫ y, w y * f (x-y) ∂μ) := by
  have hi : Integrable (fun z : ℝ × ℝ => w z.2 * f (z.1-z.2)) (volume.prod μ) :=
    ((measurePreserving_prod_sub μ volume).integrable_comp_of_integrable
      (hw.mul_prod h.integrable)).swap
  refine ⟨hi.integral_prod_left, fun t ht => ?_⟩
  have hi' : Integrable (fun z : ℝ × ℝ =>
      exp (I*t*z.1) * (w z.2 * f (z.1-z.2))) (volume.prod μ) :=
    hi.mono
      (Measurable.aestronglyMeasurable (by fun_prop : Measurable
        (fun z : ℝ × ℝ => exp (I*t*z.1))) |>.mul hi.1)
      (by simp [norm_exp])
  rw [angFT_eq_integral]
  simp only [smul_eq_mul, ← integral_const_mul]
  rw [integral_integral_swap hi']
  have e y : ∫ x : ℝ, exp (I*t*x) * (w y * f (x-y)) = 0 := by
    change angFT (fun x => w y * f (x-y)) t = 0
    rw [angFT_const_mul (w y) (fun x => f (x-y)), (h.translate y).zero t ht, mul_zero]
  simp_rw [e, integral_zero]

lemma NullOn.integral (h : NullOn M f) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    NullOn M (fun x => ∫ y, f (x-y) ∂μ) := by
  simpa using h.integral_mul (integrable_const (μ := μ) 1)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
