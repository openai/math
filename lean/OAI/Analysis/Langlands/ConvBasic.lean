module

public import OAI.Analysis.Langlands.IsSignal.SignalBasic
public import OAI.Analysis.Langlands.ConvDef
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Convolution on groups

Basic properties of `measConv` (left convolution by a measure) and `mulConv`
(convolution of scalar signals).
-/

@[expose] public section
noncomputable section

namespace OAI.Analysis.Langlands
open MeasureTheory MeasureTheory.Measure TopologicalSpace Function Filter Set
open scoped Pointwise

variable {G : Type*} [Group G] [MeasurableSpace G] {μ ν : Measure G}

section measConv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : G → E}

theorem measConv_apply (ν : Measure G) (f : G → E) (x : G) :
    measConv ν f x = ∫ y, f (y⁻¹ * x) ∂ν := rfl

@[simp] theorem measConv_zero (ν : Measure G) : measConv ν (0 : G → E) = 0 := by
  ext; simp [measConv]

theorem measConv_nonneg (ν : Measure G) {f : G → ℝ} (hf : 0 ≤ f) : 0 ≤ measConv ν f :=
  fun x ↦ integral_nonneg fun y ↦ hf (y⁻¹ * x)

theorem support_measConv {K : Set G} (hK : ν Kᶜ = 0) (f : G → E) :
    support (measConv ν f) ⊆ K * support f := by
  intro x hx
  by_contra hn
  apply hx
  refine (integral_congr_ae ?_).trans (integral_zero ..)
  have h : ∀ᵐ y ∂ν, y ∈ K := hK
  filter_upwards [h] with y hy
  exact not_ne_iff.mp fun hy' ↦ hn ⟨y, hy, y⁻¹ * x, hy', mul_inv_cancel_left ..⟩

theorem measConv_neg (ν : Measure G) (f : G → E) : measConv ν (-f) = -measConv ν f :=
  funext fun _ ↦ integral_neg _

theorem measConv_smul (ν : Measure G) (c : ℝ) (f : G → E) :
    measConv ν (c • f) = c • measConv ν f :=
  funext fun _ ↦ integral_smul ..

theorem norm_measConv_le [IsFiniteMeasure ν] {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) (x : G) :
    ‖measConv ν f x‖ ≤ C * ν.real univ :=
  norm_integral_le_of_norm_le_const <| .of_forall fun _ ↦ h _

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem measurable_measConv [MeasurableMul₂ G] [MeasurableInv G] [SFinite ν]
    (hf : Measurable f) : Measurable (measConv ν f) :=
  StronglyMeasurable.measurable <| .integral_prod_right <| hf.stronglyMeasurable.comp_measurable
    (measurable_snd.inv.mul measurable_fst)

variable [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]

omit [NormedSpace ℝ E] in
theorem IsSignal.integrable_measConv [IsFiniteMeasureOnCompacts ν]
    (hf : IsSignal f) (x : G) : Integrable (fun y ↦ f (y⁻¹ * x)) ν :=
  (hf.comp_homeomorph ((Homeomorph.inv G).trans (Homeomorph.mulRight x))).integrable

theorem measConv_add [IsFiniteMeasureOnCompacts ν] (hf : IsSignal f) (hg : IsSignal g) :
    measConv ν (f + g) = measConv ν f + measConv ν g :=
  funext fun x ↦ integral_add (hf.integrable_measConv x) (hg.integrable_measConv x)

theorem measConv_sub [IsFiniteMeasureOnCompacts ν] (hf : IsSignal f) (hg : IsSignal g) :
    measConv ν (f - g) = measConv ν f - measConv ν g :=
  funext fun x ↦ integral_sub (hf.integrable_measConv x) (hg.integrable_measConv x)

theorem IsSignal.measConv [MeasurableMul₂ G] [IsFiniteMeasure ν]
    (hf : IsSignal f) (h : ∃ K, IsCompact K ∧ ν Kᶜ = 0) : IsSignal (measConv ν f) where
  measurable := measurable_measConv hf.measurable
  hasCompactSupport := by
    obtain ⟨K, hc, hK⟩ := h
    exact .of_support_subset_isCompact (hc.mul hf.hasCompactSupport)
      ((support_measConv hK f).trans (mul_subset_mul_left (subset_tsupport _)))
  bdd := by
    obtain ⟨C, hC⟩ := hf.bdd
    exact ⟨_, norm_measConv_le hC⟩

end measConv

section mulConv

variable {𝕜 : Type*} [RCLike 𝕜] {f f' g g' : G → 𝕜}

theorem mulConv_apply (μ : Measure G) (f g : G → 𝕜) (x : G) :
    mulConv μ f g x = ∫ y, f y * g (y⁻¹ * x) ∂μ := rfl

@[simp] theorem zero_mulConv (μ : Measure G) (g : G → 𝕜) : mulConv μ 0 g = 0 := by
  ext; simp [mulConv]

@[simp] theorem mulConv_zero (μ : Measure G) (f : G → 𝕜) : mulConv μ f 0 = 0 := by
  ext; simp [mulConv]

theorem mulConv_nonneg (μ : Measure G) {f g : G → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ mulConv μ f g :=
  fun x ↦ integral_nonneg fun y ↦ mul_nonneg (hf y) (hg (y⁻¹ * x))

theorem support_mulConv (μ : Measure G) (f g : G → 𝕜) :
    support (mulConv μ f g) ⊆ support f * support g := by
  intro x hx
  by_contra hn
  apply hx
  refine (integral_congr_ae ?_).trans (integral_zero ..)
  exact .of_forall fun y ↦ not_ne_iff.mp fun hy ↦
    hn ⟨y, left_ne_zero_of_mul hy, y⁻¹ * x, right_ne_zero_of_mul hy, mul_inv_cancel_left ..⟩

theorem mulConv_congr_ae_left (hf : f =ᵐ[μ] f') (g : G → 𝕜) :
    mulConv μ f g = mulConv μ f' g :=
  funext fun _ ↦ integral_congr_ae (hf.mul (.refl ..))

theorem mulConv_mul_left [MeasurableMul G] [IsMulLeftInvariant μ]
    (f g : G → 𝕜) (z x : G) :
    mulConv μ f g (z * x) = mulConv μ (fun y ↦ f (z * y)) g x := by
  unfold mulConv
  rw [← integral_mul_left_eq_self _ z]
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem mulConv_mul_right (μ : Measure G) (f g : G → 𝕜) (x z : G) :
    mulConv μ f g (x * z) = mulConv μ f (fun y ↦ g (y * z)) x := by
  simp only [mulConv, mul_assoc]

theorem mulConv_inv [MeasurableMul G] [IsMulLeftInvariant μ]
    (f g : G → 𝕜) (x : G) :
    mulConv μ f g x⁻¹ = mulConv μ (fun y ↦ g y⁻¹) (fun y ↦ f y⁻¹) x := by
  unfold mulConv
  rw [← integral_mul_left_eq_self _ x⁻¹]
  simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
  simp_rw [mul_comm _ (g _)]

theorem norm_mulConv_le_right (hf : Integrable f μ) {C : ℝ}
    (hg : ∀ x, ‖g x‖ ≤ C) (x : G) :
    ‖mulConv μ f g x‖ ≤ (∫ y, ‖f y‖ ∂μ) * C := by
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (hf.norm.mul_const _) <| .of_forall fun y ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)

section unimodular

variable [MeasurableMul G] [MeasurableInv G] [IsMulLeftInvariant μ] [IsInvInvariant μ]

theorem mulConv_eq_swap (f g : G → 𝕜) (x : G) :
    mulConv μ f g x = ∫ y, f (x * y⁻¹) * g y ∂μ := by
  unfold mulConv
  rw [← integral_mul_left_eq_self _ x, ← integral_inv_eq_self]
  simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

theorem mulConv_congr_ae_right (f : G → 𝕜) (hg : g =ᵐ[μ] g') :
    mulConv μ f g = mulConv μ f g' := by
  ext
  rw [mulConv_eq_swap, mulConv_eq_swap]
  exact integral_congr_ae (EventuallyEq.mul (.refl ..) hg)

theorem norm_mulConv_le_left {C : ℝ} (hf : ∀ x, ‖f x‖ ≤ C)
    (hg : Integrable g μ) (x : G) :
    ‖mulConv μ f g x‖ ≤ C * ∫ y, ‖g y‖ ∂μ := by
  rw [← integral_const_mul, mulConv_eq_swap]
  exact norm_integral_le_of_norm_le (hg.norm.const_mul _) <| .of_forall fun y ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hf _) (norm_nonneg _)

end unimodular

theorem smul_mulConv (μ : Measure G) (c : 𝕜) (f g : G → 𝕜) :
    mulConv μ (c • f) g = c • mulConv μ f g := by
  ext
  simp only [mulConv, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem mulConv_smul (μ : Measure G) (f : G → 𝕜) (c : 𝕜) (g : G → 𝕜) :
    mulConv μ f (c • g) = c • mulConv μ f g := by
  ext
  simp only [mulConv, Pi.smul_apply, smul_eq_mul, mul_left_comm (f _) c, integral_const_mul]

theorem neg_mulConv (μ : Measure G) (f g : G → 𝕜) :
    mulConv μ (-f) g = -mulConv μ f g := by
  simpa only [neg_one_smul] using smul_mulConv μ (-1) f g

theorem mulConv_neg (μ : Measure G) (f g : G → 𝕜) :
    mulConv μ f (-g) = -mulConv μ f g := by
  simpa only [neg_one_smul] using mulConv_smul μ f (-1) g

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem measurable_mulConv [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ]
    (hf : Measurable f) (hg : Measurable g) : Measurable (mulConv μ f g) :=
  StronglyMeasurable.measurable <| .integral_prod_right <|
    (hf.comp measurable_snd).stronglyMeasurable.mul <|
      hg.stronglyMeasurable.comp_measurable (measurable_snd.inv.mul measurable_fst)

variable [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
         [IsFiniteMeasureOnCompacts μ]

theorem IsSignal.integrable_mulConv (hf : IsSignal f) (hg : IsSignal g) (x : G) :
    Integrable (fun y ↦ f y * g (y⁻¹ * x)) μ :=
  (hf.mul <| hg.comp_homeomorph ((Homeomorph.inv G).trans (Homeomorph.mulRight x))).integrable

theorem add_mulConv (hf : IsSignal f) (hf' : IsSignal f') (hg : IsSignal g) :
    mulConv μ (f + f') g = mulConv μ f g + mulConv μ f' g := by
  ext x
  simp only [mulConv, Pi.add_apply, add_mul]
  exact integral_add (hf.integrable_mulConv hg x) (hf'.integrable_mulConv hg x)

theorem mulConv_add (hf : IsSignal f) (hg : IsSignal g) (hg' : IsSignal g') :
    mulConv μ f (g + g') = mulConv μ f g + mulConv μ f g' := by
  ext x
  simp only [mulConv, Pi.add_apply, mul_add]
  exact integral_add (hf.integrable_mulConv hg x) (hf.integrable_mulConv hg' x)

theorem sub_mulConv (hf : IsSignal f) (hf' : IsSignal f') (hg : IsSignal g) :
    mulConv μ (f - f') g = mulConv μ f g - mulConv μ f' g := by
  rw [sub_eq_add_neg, add_mulConv hf hf'.neg hg, neg_mulConv, ← sub_eq_add_neg]

theorem mulConv_sub (hf : IsSignal f) (hg : IsSignal g) (hg' : IsSignal g') :
    mulConv μ f (g - g') = mulConv μ f g - mulConv μ f g' := by
  rw [sub_eq_add_neg, mulConv_add hf hg hg'.neg, mulConv_neg, ← sub_eq_add_neg]

theorem mulConv_mono {f f' g g' : G → ℝ}
    (hf : IsSignal f) (hg : IsSignal g) (hf' : IsSignal f') (hg' : IsSignal g')
    (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (hf₁ : f ≤ f') (hg₁ : g ≤ g') :
    mulConv μ f g ≤ mulConv μ f' g' :=
  fun x ↦ integral_mono (hf.integrable_mulConv hg x) (hf'.integrable_mulConv hg' x)
    fun y ↦ mul_le_mul (hf₁ y) (hg₁ _) (hg0 _) ((hf0 y).trans (hf₁ y))

theorem norm_mulConv_le_mulConv_norm (hf : IsSignal f) (hg : IsSignal g) (x : G) :
    ‖mulConv μ f g x‖ ≤ mulConv μ (fun y ↦ ‖f y‖) (fun y ↦ ‖g y‖) x :=
  norm_integral_le_of_norm_le (hf.norm.integrable_mulConv hg.norm x)
    (.of_forall fun _ ↦ (norm_mul ..).le)

theorem IsSignal.mulConv [MeasurableMul₂ G] [SFinite μ]
    (hf : IsSignal f) (hg : IsSignal g) : IsSignal (mulConv μ f g) where
  measurable := measurable_mulConv hf.measurable hg.measurable
  hasCompactSupport :=
    .of_support_subset_isCompact (hf.hasCompactSupport.mul hg.hasCompactSupport)
      ((support_mulConv μ f g).trans (mul_subset_mul (subset_tsupport _) (subset_tsupport _)))
  bdd := by
    obtain ⟨C, hC⟩ := hg.bdd
    exact ⟨_, norm_mulConv_le_right hf.integrable hC⟩

end mulConv

end OAI.Analysis.Langlands
