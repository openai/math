module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTransform -- internal
import Mathlib.Analysis.Fourier.LpSpace -- internal
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

-- internal

/-!
# Euclidean Fourier inversion and Plancherel

Here we transport from mathlib on EuclideanSpace: ordinary volume in our
coordinates equals volume there, and frequencies rescaled by 2π match our
convention. To apply Plancherel to L¹ ∩ L² we identify the L² Fourier
transform with the integral version almost everywhere; this follows from
testing on smooth functions and mathlib's compatibility theorem for the
Fourier transform on tempered distributions.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open MeasureTheory Filter
open scoped Real ContDiff ComplexConjugate Topology

variable {d : ℕ} {f g : X d → ℂ}

-- begin internal

open scoped FourierTransform
open WithLp

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev ξEu (x : E d) : X d := (2*π) • ofLp x

private lemma vp : MeasurePreserving (ofLp : E d → X d) :=
  PiLp.volume_preserving_ofLp _

private lemma emb : MeasurableEmbedding (ofLp : E d → X d) :=
  (MeasurableEquiv.toLp 2 (X d)).symm.measurableEmbedding

private lemma intEu (h : X d → ℂ) :
    (∫ x, h (ξEu x)) = cvol d • ∫ ξ, h ξ := by
  rw [vp.integral_comp emb (fun x => h ((2*π) • x)), Measure.integral_comp_smul,
    abs_of_pos (by positivity)]
  simp [X, cvol]

private lemma ftEu (f : X d → ℂ) :
    𝓕 ((f ∘ ofLp) : E d → ℂ) = fun x => ft f (ξEu x) := by
  funext x
  rw [Real.fourier_eq', ft, ← vp.integral_comp emb]
  simp [EuclideanSpace.inner_eq_star_dotProduct, ξEu, wave, smul_dotProduct,
    smul_eq_mul, mul_comm Complex.I]

-- end internal

/-- Pointwise inversion at continuity points (integrable input and transform). -/
theorem ift_ft_apply (hf : Integrable f) (ht : Integrable (ft f))
    {x : X d} (hc : ContinuousAt f x) : ift (ft f) x = f x := /-impl-/ by
  have hf' : Integrable ((f ∘ ofLp) : E d → ℂ) := vp.integrable_comp_of_integrable hf
  have ht' : Integrable (𝓕 ((f ∘ ofLp) : E d → ℂ)) := by
    rw [ftEu]
    exact vp.integrable_comp_of_integrable (ht.comp_smul (show (2*π) ≠ 0 by positivity))
  have hc' : ContinuousAt (f ∘ ofLp) (toLp 2 x) :=
    ContinuousAt.comp (g := f) (f := ofLp) hc (PiLp.continuous_ofLp _ _).continuousAt
  refine Eq.trans ?_ (hf'.fourierInv_fourier_eq ht' hc')
  rw [Real.fourierInv_eq', ftEu, ift, ← intEu]
  simp [EuclideanSpace.inner_eq_star_dotProduct, ξEu, wave, smul_dotProduct,
    smul_eq_mul, mul_comm Complex.I, dotProduct_comm x]

theorem ift_ft (hf : Integrable f) (ht : Integrable (ft f))
    (hc : Continuous f) : ift (ft f) = f := /-impl-/
  funext fun _ => ift_ft_apply hf ht hc.continuousAt

theorem ft_ift_apply (hf : Integrable f) (ht : Integrable (ift f))
    {x : X d} (hc : ContinuousAt f x) : ft (ift f) x = f x := /-impl-/ by
  rw [funext (ift_eq f), ft_smul, ft_reflect, Pi.smul_apply, ← ift_eq,
    ift_ft_apply hf (integrable_ift_iff.mp ht) hc]

theorem ft_ift (hf : Integrable f) (ht : Integrable (ift f))
    (hc : Continuous f) : ft (ift f) = f := /-impl-/
  funext fun _ => ft_ift_apply hf ht hc.continuousAt

theorem ift_ft_compact (hf : ContDiff ℝ (d+1 : ℕ) f)
    (hc : HasCompactSupport f) : ift (ft f) = f := /-impl-/
  ift_ft (hf.continuous.integrable_of_hasCompactSupport hc)
    (integrable_ft_compact hf hc) hf.continuous

theorem ft_ift_compact (hf : ContDiff ℝ (d+1 : ℕ) f)
    (hc : HasCompactSupport f) : ft (ift f) = f := /-impl-/
  ft_ift (hf.continuous.integrable_of_hasCompactSupport hc)
    (integrable_ift_compact hf hc) hf.continuous

/-! ## L² results -/

-- begin internal

private lemma ft_consistency {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {F : V → ℂ}
    (hf : Integrable F) (h₂ : MemLp F 2 volume) :
    (fun x => (𝓕 (h₂.toLp F)) x) =ᵐ[volume] 𝓕 F := by
  have hc : Continuous (𝓕 F) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hd hK
  let φ := (hK.comp_left (show (Complex.ofReal 0) = 0 by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hd)
  simp_rw [← Complex.coe_smul]
  change (∫ x, φ x • (𝓕 (h₂.toLp F)) x) = ∫ x, φ x • 𝓕 F x
  rw [← Lp.toTemperedDistribution_apply, ← Lp.fourier_toTemperedDistribution_eq,
    TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, SchwartzMap.fourier_coe]
  trans ∫ x, (𝓕 (φ : V → ℂ)) x • F x
  · exact integral_congr_ae (.smul (.refl ..) h₂.coeFn_toLp)
  · simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
      Real.continuous_fourierChar continuous_inner φ.integrable hf

private lemma aeEu (hf : Integrable f) (h₂ : MemLp f 2 volume) :
    (fun x => (𝓕 ((h₂.comp_measurePreserving vp).toLp _)) x) =ᵐ[volume]
      fun x => ft f (ξEu x) := by
  exact (ft_consistency (vp.integrable_comp_of_integrable hf) _).trans
    (EventuallyEq.of_eq (ftEu f))

private lemma innerEu {F G : Lp (α := E d) ℂ 2 volume} {a b : E d → ℂ}
    (ha : (F : E d → ℂ) =ᵐ[volume] a) (hb : (G : E d → ℂ) =ᵐ[volume] b) :
    inner ℂ F G = ∫ x, conj (a x) * b x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha, hb] with x hx hy
  simp [hx, hy, mul_comm]

-- end internal

theorem memLp_ft (hf : Integrable f) (hf2 : MemLp f 2 volume) :
    MemLp (ft f) 2 volume := /-impl-/ by
  rw [memLp_two_iff_integrable_sq_norm (continuous_ft hf).aestronglyMeasurable,
    ← integrable_comp_smul_iff _ _ (show (2*π) ≠ 0 by positivity), ← vp.integrable_comp_emb emb]
  have h := (Lp.memLp _).ae_eq (aeEu hf hf2)
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

theorem memLp_ift (hf : Integrable f) (hf2 : MemLp f 2 volume) :
    MemLp (ift f) 2 volume := /-impl-/ by
  rw [funext (ift_eq f)]
  have h := (memLp_ft hf hf2).comp_measurePreserving (Measure.measurePreserving_neg _)
  exact h.const_smul (cvol d)

theorem parseval_ft (hf : Integrable f) (hf2 : MemLp f 2 volume)
    (hg : Integrable g) (hg2 : MemLp g 2 volume) :
    cvol d • (∫ ξ, conj (ft f ξ) * ft g ξ) = ∫ x, conj (f x) * g x := /-impl-/ by
  rw [← intEu, ← innerEu (aeEu hf hf2) (aeEu hg hg2), Lp.inner_fourier_eq,
    innerEu (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)]
  exact vp.integral_comp emb (fun x => conj (f x) * g x)

theorem plancherel_ft (hf : Integrable f) (hf2 : MemLp f 2 volume) :
    cvol d * (∫ ξ, ‖ft f ξ‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := /-impl-/ by
  simpa [Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal] using
    congrArg Complex.re (parseval_ft hf hf2 hf hf2)

theorem parseval_ift (hf : Integrable f) (hf2 : MemLp f 2 volume)
    (hg : Integrable g) (hg2 : MemLp g 2 volume) :
    (∫ x, conj (ift f x) * ift g x) = cvol d • ∫ ξ, conj (f ξ) * g ξ := /-impl-/ by
  rw [← parseval_ft hf hf2 hg hg2, ← integral_smul, ← integral_smul,
    ← integral_neg_eq_self (fun x => conj (ift f x) * ift g x)]
  congr 1
  funext x
  simp [ift_eq, Complex.real_smul]; ring

theorem plancherel_ift (hf : Integrable f) (hf2 : MemLp f 2 volume) :
    (∫ x, ‖ift f x‖ ^ 2) = cvol d * ∫ ξ, ‖f ξ‖ ^ 2 := /-impl-/ by
  simpa [Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal] using
    congrArg Complex.re (parseval_ift hf hf2 hf hf2)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
