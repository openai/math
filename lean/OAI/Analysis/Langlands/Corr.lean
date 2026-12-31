module

public import OAI.Analysis.Langlands.IsSignal.SignalBasic
public import OAI.Analysis.Langlands.ConvDef
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Correlation of signals
-/

@[expose] public section
noncomputable section

open MeasureTheory Function Filter
open scoped ComplexConjugate

namespace OAI.Analysis.Langlands

variable {G 𝕜 : Type*} [Group G] [MeasurableSpace G] [RCLike 𝕜]
  (μ : Measure G) (f g : G → 𝕜)

/-- (Multiplicative) cross-correlation, conjugating the first entry. -/
def mulCorr (x : G) : 𝕜 := ∫ y, conj (f y) * g (y * x) ∂μ

@[simp] lemma mulCorr_zero_right : mulCorr μ f 0 = 0 := by
  ext; simp [mulCorr]

@[simp] lemma mulCorr_zero_left : mulCorr μ 0 f = 0 := by
  ext; simp [mulCorr]

lemma mulCorr_smul_left (c : 𝕜) : mulCorr μ (c • f) g = conj c • mulCorr μ f g := by
  ext; simp [mulCorr, mul_assoc, integral_const_mul]

lemma mulCorr_smul_right (c : 𝕜) : mulCorr μ f (c • g) = c • mulCorr μ f g := by
  ext; simp [mulCorr, ← mul_left_comm c, integral_const_mul]

lemma mulCorr_eq_mulConv [MeasurableInv G] [μ.IsInvInvariant] :
    mulCorr μ f g = mulConv μ (fun y => conj (f y⁻¹)) g := by
  ext
  unfold mulCorr mulConv
  rw [← integral_inv_eq_self]

lemma mulCorr_mul_left [MeasurableMul G] [μ.IsMulLeftInvariant] (a : G) :
    mulCorr μ (fun y => f (a * y)) (fun y => g (a * y)) = mulCorr μ f g := by
  ext
  unfold mulCorr
  simp_rw [← mul_assoc a]
  exact integral_mul_left_eq_self (fun y => conj (f y) * g (y * _)) _

lemma mulCorr_real (f g : G → ℝ) (x : G) :
    mulCorr μ f g x = ∫ y, f y * g (y * x) ∂μ := rfl

@[norm_cast] lemma ofReal_mulCorr (f g : G → ℝ) (x : G) :
    ((mulCorr μ f g x : ℝ) : ℂ) = mulCorr μ (fun y => (f y : ℂ)) (fun y => (g y : ℂ)) x := by
  simp_rw [mulCorr_real, mulCorr, ← integral_complex_ofReal, Complex.ofReal_mul,
    Complex.conj_ofReal]

section Right

variable [MeasurableMul G] [μ.IsMulRightInvariant]

lemma mulCorr_mul_right (a b x : G) :
    mulCorr μ (fun y => f (y * a)) (fun y => g (y * b)) x =
      mulCorr μ f g (a⁻¹ * x * b) := by
  unfold mulCorr
  rw [← integral_mul_right_eq_self _ a⁻¹]
  simp_rw [inv_mul_cancel_right, mul_assoc]

lemma mulCorr_inv (x : G) : mulCorr μ f g x⁻¹ = conj (mulCorr μ g f x) := by
  unfold mulCorr
  rw [← integral_mul_right_eq_self _ x, ← integral_conj]
  simp_rw [mul_inv_cancel_right, map_mul, RCLike.conj_conj, mul_comm _ (g _)]

variable {μ f g}

lemma mulCorr_congr {f' g' : G → 𝕜} (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    mulCorr μ f g = mulCorr μ f' g' := by
  ext x
  apply integral_congr_ae
  have : ∀ᵐ y ∂μ, g (y * x) = g' (y * x) :=
    hg.comp_tendsto (measurePreserving_mul_right μ x).quasiMeasurePreserving.tendsto_ae
  filter_upwards [hf, this] with y h₁ h₂ using by rw [h₁, h₂]

end Right

open scoped Pointwise in
lemma support_mulCorr_subset : support (mulCorr μ f g) ⊆ (support f)⁻¹ * support g := by
  intro x hx
  obtain ⟨y, hy⟩ : ∃ y, f y ≠ 0 ∧ g (y * x) ≠ 0 := by
    by_contra! h
    have h' (y) : conj (f y) * g (y * x) = 0 := by
      by_cases hy : f y = 0
      · simp [hy]
      · simp [h y hy]
    exact hx <| by simp [mulCorr, h']
  exact ⟨y⁻¹, by simpa using hy.1, y * x, hy.2, inv_mul_cancel_left _ _⟩

variable {f g} [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
  [MeasurableSpace 𝕜] [BorelSpace 𝕜] [ProperSpace 𝕜] [IsFiniteMeasureOnCompacts μ]

lemma integrable_mulCorr (hf : IsSignal f) (hg : IsSignal g) (x) :
    Integrable (fun y => conj (f y) * g (y * x)) μ :=
  ((hf.map RCLike.continuous_conj (map_zero _)).mul
    (hg.comp_homeomorph (Homeomorph.mulRight x))).integrable

lemma mulCorr_add_left {f' : G → 𝕜} (hf : IsSignal f) (hf' : IsSignal f') (hg : IsSignal g) :
    mulCorr μ (f + f') g = mulCorr μ f g + mulCorr μ f' g := by
  ext
  simp only [mulCorr, Pi.add_apply, map_add, add_mul]
  exact integral_add (integrable_mulCorr μ hf hg _) (integrable_mulCorr μ hf' hg _)

lemma mulCorr_add_right {g' : G → 𝕜} (hf : IsSignal f) (hg : IsSignal g) (hg' : IsSignal g') :
    mulCorr μ f (g + g') = mulCorr μ f g + mulCorr μ f g' := by
  ext
  simp only [mulCorr, Pi.add_apply, mul_add]
  exact integral_add (integrable_mulCorr μ hf hg _) (integrable_mulCorr μ hf hg' _)

variable [SFinite μ] [MeasurableMul₂ G] {X : Type*} [MeasurableSpace X]
  {a : X → G} (ν : Measure X) [IsFiniteMeasure ν]

omit [IsTopologicalGroup G] [BorelSpace G]

omit [SFinite μ] in
lemma integrable_mulCorr_prod (hf : IsSignal f) (hg : IsSignal g) (ha : Measurable a) :
    Integrable (fun p => conj (f p.1) * g (p.1 * a p.2)) (μ.prod ν) := by
  obtain ⟨C, hC⟩ := hg.bdd
  refine ((hf.integrable (μ := μ)).norm.mul_const C).comp_fst (ν := ν) |>.mono' ?_ ?_
  · exact ((RCLike.continuous_conj.measurable.comp (hf.measurable.comp measurable_fst)).mul
      (hg.measurable.comp (measurable_fst.mul (ha.comp measurable_snd)))).aestronglyMeasurable
  · filter_upwards with p
    simpa [norm_mul] using mul_le_mul_of_nonneg_left (hC (p.1 * a p.2)) (norm_nonneg (f p.1))

lemma integrable_mulCorr_comp (hf : IsSignal f) (hg : IsSignal g) (ha : Measurable a) :
    Integrable (fun x => mulCorr μ f g (a x)) ν :=
  (integrable_mulCorr_prod μ ν hf hg ha).integral_prod_right

lemma integral_mulCorr (hf : IsSignal f) (hg : IsSignal g) (ha : Measurable a) :
    ∫ x, mulCorr μ f g (a x) ∂ν =
      ∫ y, conj (f y) * (∫ x, g (y * a x) ∂ν) ∂μ := by
  simp_rw [← integral_const_mul]
  exact (integral_integral_swap (integrable_mulCorr_prod μ ν hf hg ha)).symm

end OAI.Analysis.Langlands
