module

public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Pleasant
public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Attr

/-!
# Algebraic averages: linearity, inequalities, Fubini and maps
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace OAI.NumberTheory.BSD.RADCOM.Gauss
public section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

section algebra

variable (μ : Measure X)
  {E F G : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

theorem avg_congr {μ : Measure X} {f g : X → E} (h : ∀ x, f x = g x) :
    avg μ f = avg μ g := congrArg _ (funext h)

@[avg_pull] theorem avg_zero : avg μ (fun _ ↦ (0 : E)) = 0 := (avgLM μ).map_zero

@[avg_pull] theorem avg_add (f g : X → E) :
    avg μ (fun x ↦ f x + g x) = avg μ f + avg μ g :=
  (avgLM μ).map_add f g

@[avg_pull] theorem avg_sub (f g : X → E) :
    avg μ (fun x ↦ f x - g x) = avg μ f - avg μ g :=
  (avgLM μ).map_sub f g

@[avg_pull] theorem avg_neg (f : X → E) :
    avg μ (fun x ↦ -f x) = -avg μ f :=
  (avgLM μ).map_neg f

@[avg_pull] theorem avg_smul (c : ℝ) (f : X → E) :
    avg μ (fun x ↦ c • f x) = c • avg μ f :=
  (avgLM μ).map_smul c f

@[avg_pull] theorem avg_const_mul (c : ℝ) (f : X → ℝ) :
    avg μ (fun x ↦ c * f x) = c * avg μ f := avg_smul μ c f

@[avg_pull] theorem avg_mul_const (f : X → ℝ) (c : ℝ) :
    avg μ (fun x ↦ f x * c) = avg μ f * c := by
  simpa only [mul_comm c] using avg_const_mul μ c f

@[avg_pull] theorem avg_div (f : X → ℝ) (c : ℝ) :
    avg μ (fun x ↦ f x / c) = avg μ f / c := by
  simp only [div_eq_mul_inv, avg_mul_const]

@[avg_pull] theorem avg_sum {ι : Type*} (s : Finset ι) (f : ι → X → E) :
    avg μ (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, avg μ (f i) := by
  have : (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i :=
    funext fun x ↦ (Finset.sum_apply ..).symm
  rw [this]
  exact map_sum (avgLM μ) f s

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

@[avg_pull] theorem avg_smul_const (f : X → ℝ) (c : E) :
    avg μ (fun x ↦ f x • c) = avg μ f • c :=
  avg_linear μ (LinearMap.toSpanSingleton ℝ E c) f

@[avg_pull] theorem avg_const [IsProbabilityMeasure μ] (c : E) :
    avg μ (fun _ ↦ c) = c := by
  have h : avg μ (fun _ ↦ (1 : ℝ)) = 1 := by
    rw [avg_eq (integrable_const _)]
    simp
  simpa only [h, one_smul] using avg_smul_const μ (fun _ ↦ 1) c

attribute [avg_pull] avg_linear

omit [FiniteDimensional ℝ F] in
@[avg_pull] theorem avg_bilinear_const [FiniteDimensional ℝ G]
    (L : E →ₗ[ℝ] F →ₗ[ℝ] G) (f : X → E) (y : F) :
    avg μ (fun x ↦ L (f x) y) = L (avg μ f) y :=
  avg_linear μ (L.flip y) f

@[avg_pull] theorem avg_fst (f : X → E × F) :
    avg μ (fun x ↦ (f x).1) = (avg μ f).1 :=
  avg_linear μ (LinearMap.fst ℝ E F) f

@[avg_pull] theorem avg_snd (f : X → E × F) :
    avg μ (fun x ↦ (f x).2) = (avg μ f).2 :=
  avg_linear μ (LinearMap.snd ℝ E F) f

@[avg_pull] theorem avg_pair (f : X → E) (g : X → F) :
    avg μ (fun x ↦ (f x, g x)) = (avg μ f, avg μ g) :=
  Prod.ext (avg_fst μ _).symm (avg_snd μ _).symm

theorem avg_apply {ι : Type*} [Finite ι] (f : X → ι → E) (i : ι) :
    avg μ (fun x ↦ f x i) = avg μ f i :=
  avg_linear μ (LinearMap.proj i) f

end algebra

section clm
variable (μ : Measure X)
  {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G]

section
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  [FiniteDimensional ℝ E]

@[avg_pull] theorem avg_clm [FiniteDimensional ℝ F] (L : E →L[ℝ] F) (f : X → E) :
    avg μ (fun x ↦ L (f x)) = L (avg μ f) :=
  avg_linear μ L.toLinearMap f

@[avg_pull] theorem avg_clm_const [FiniteDimensional ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G) (f : X → E) (y : F) :
    avg μ (fun x ↦ L (f x) y) = L (avg μ f) y :=
  avg_clm μ (L.flip y) f

end

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

@[avg_pull] theorem avg_const_inner (y : E) (f : X → E) :
    avg μ (fun x ↦ ⟪y, f x⟫) = ⟪y, avg μ f⟫ :=
  avg_linear μ (innerₛₗ ℝ y) f

@[avg_pull] theorem avg_inner_const (f : X → E) (y : E) :
    avg μ (fun x ↦ ⟪f x, y⟫) = ⟪avg μ f, y⟫ := by
  simpa only [real_inner_comm y] using avg_const_inner μ y f

end clm

section eta
/-! η-short companion rules help `simp only [avg_pull]` when a
const + id, const • id, etc. occurs. -/
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
  [AddCommGroup F] [Module ℝ F] (μ : Measure E)

@[avg_pull] theorem avg_smul_id (c : ℝ) :
    avg μ (fun x ↦ c • x) = c • avg μ (fun x ↦ x) := avg_smul μ c _

@[avg_pull] theorem avg_mul_id (μ : Measure ℝ) (c : ℝ) :
    avg μ (fun x ↦ c * x) = c * avg μ (fun x ↦ x) := avg_const_mul μ c _

@[avg_pull] theorem avg_neg_id :
    avg μ (fun x ↦ -x) = -avg μ (fun x ↦ x) := avg_neg μ _

@[avg_pull] theorem avg_add_id (c : E) :
    avg μ (fun x ↦ c + x) = avg μ (fun _ ↦ c) + avg μ (fun x ↦ x) :=
  avg_add μ _ _

@[avg_pull] theorem avg_sub_id (c : E) :
    avg μ (fun x ↦ c - x) = avg μ (fun _ ↦ c) - avg μ (fun x ↦ x) :=
  avg_sub μ _ _

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

@[avg_pull] theorem avg_linear_id (L : E →ₗ[ℝ] F) :
    avg μ (fun x ↦ L x) = L (avg μ (fun x ↦ x)) :=
  avg_linear μ L _

@[avg_pull] theorem avg_pair_id (c : F) :
    avg μ (fun x ↦ (c,x)) = (avg μ (fun _ ↦ c), avg μ (fun x ↦ x)) :=
  avg_pair μ _ _

variable [MeasurableSpace F]

@[avg_pull] theorem avg_fst_id (μ : Measure (E × F)) :
    avg μ (fun x ↦ x.1) = (avg μ (fun x ↦ x)).1 := avg_fst μ _

@[avg_pull] theorem avg_snd_id (μ : Measure (E × F)) :
    avg μ (fun x ↦ x.2) = (avg μ (fun x ↦ x)).2 := avg_snd μ _

end eta

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [MeasurableSpace E] (μ : Measure E)

@[avg_pull] theorem avg_clm_id [NormedSpace ℝ E] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (L : E →L[ℝ] F) :
    avg μ (fun x ↦ L x) = L (avg μ (fun x ↦ x)) := avg_clm μ L _

@[avg_pull] theorem avg_inner_id [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (c : E) :
    avg μ (fun x ↦ ⟪c,x⟫) = ⟪c,avg μ (fun x ↦ x)⟫ := avg_const_inner μ c _

end

section maps
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {μ : Measure X} {ν : Measure Y} {g : X → Y}

theorem avg_comp_of_integrable (hg : MeasurePreserving g μ ν) {f : Y → E}
    (hf : Integrable f ν) :
    avg μ (fun x ↦ f (g x)) = avg ν f := by
  have hc : Integrable (fun x ↦ f (g x)) μ :=
    (hg.integrable_comp hf.aestronglyMeasurable).mpr hf
  rw [avg_eq hc, avg_eq hf]
  rw [← hg.map_eq]
  exact (integral_map hg.measurable.aemeasurable
    (hg.map_eq.symm ▸ hf.aestronglyMeasurable)).symm

theorem avg_comp [PseudoMetricSpace Y] [Zero Y] [Nice ν]
    (hg : MeasurePreserving g μ ν) (f : Y → E) (hf : Pleasant f) :
    avg μ (fun x ↦ f (g x)) = avg ν f :=
  avg_comp_of_integrable hg hf.integrable

end maps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [PseudoMetricSpace X] [Zero X] [PseudoMetricSpace Y] [Zero Y]

instance (μ : Measure X) (ν : Measure Y) [Nice μ] [Nice ν] : Nice (μ.prod ν) := by
  have := Nice.borel μ
  have := Nice.sc μ
  have := Nice.finite (μ := μ)
  have := Nice.borel ν
  have := Nice.sc ν
  have := Nice.finite (μ := ν)
  refine ⟨inferInstance, inferInstance, inferInstance, fun n ↦ ?_⟩

  refine (((Nice.moments (μ := μ) n).comp_fst ν).add
    ((Nice.moments (μ := ν) n).comp_snd μ)).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_of_nonneg (by positivity), Prod.dist_eq]
  rcases max_choice (dist z.1 (0 : X)) (dist z.2 (0 : Y)) with h | h
  · rw [Prod.fst_zero, Prod.snd_zero, h]
    exact le_add_of_nonneg_right (by positivity)
  · rw [Prod.fst_zero, Prod.snd_zero, h]
    exact le_add_of_nonneg_left (by positivity)

omit [MeasurableSpace X] in
theorem Pleasant.avg_param {f : X × Y → E} (hf : Pleasant f) (ν : Measure Y) [Nice ν] :
    Pleasant (fun x ↦ avg ν (fun y ↦ f (x,y))) := by
  have eq (x : X) : avg ν (fun y ↦ f (x,y)) = ∫ y, f (x,y) ∂ν :=
    avg_eq (Pleasant.integrable (by fun_prop))
  simp_rw [eq]
  constructor
  · intro s hs
    have := hs.separableSpace
    have := Nice.sc ν
    have := Nice.borel ν
    have := Nice.finite (μ := ν)
    borelize X
    change StronglyMeasurable[borel s] _
    rw [← @BorelSpace.measurable_eq s _ inferInstance _]
    have h : StronglyMeasurable (fun z : s × Y ↦ ((z.1 : X),z.2)) :=
      Continuous.stronglyMeasurable (by fun_prop)
    exact StronglyMeasurable.integral_prod_right (hf.comp_stronglyMeasurable h)

  · obtain ⟨C,n,hC,h⟩ := hf.growth
    refine ⟨∫ y, C*(1+dist y 0)^n ∂ν, n, integral_nonneg (fun y ↦ by positivity), ?_⟩
    intro x
    rw [dist_zero_right, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (((Nice.moments n).const_mul C).mul_const _)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [← dist_zero_right, mul_assoc, ← mul_pow]
    refine (h (x,y)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ?_ n) hC)
    rw [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, add_max]
    exact max_le (le_mul_of_one_le_left (by positivity) (by simp))
      (le_mul_of_one_le_right (by positivity) (by simp))

omit [MeasurableSpace X] in
@[fun_prop] theorem pleasant_avg (ν : Measure Y) [Nice ν]
    {f : X → Y → E} (hf : Pleasant (fun z : X × Y ↦ f z.1 z.2)) :
    Pleasant (fun x ↦ avg ν (f x)) :=
  hf.avg_param ν

section fubini
variable {μ : Measure X} {ν : Measure Y} [Nice μ] [Nice ν]
  {f : X × Y → E}

theorem avg_prod (hf : Pleasant f) :
    avg (μ.prod ν) f = avg μ (fun x ↦ avg ν (fun y ↦ f (x,y))) := by
  have := Nice.finite (μ := μ)
  have := Nice.finite (μ := ν)
  rw [avg_eq hf.integrable, avg_eq (hf.avg_param ν).integrable, integral_prod f hf.integrable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    (avg_eq (Pleasant.integrable (by fun_prop))).symm)

theorem avg_prod_symm (hf : Pleasant f) :
    avg (μ.prod ν) f = avg ν (fun y ↦ avg μ (fun x ↦ f (x,y))) := by
  have := Nice.finite (μ := μ)
  have := Nice.finite (μ := ν)
  have h : Pleasant (fun y ↦ avg μ (fun x ↦ f (x,y))) := by fun_prop
  rw [avg_eq hf.integrable, avg_eq h.integrable, integral_prod_symm f hf.integrable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦
    (avg_eq (Pleasant.integrable (by fun_prop))).symm)

theorem avg_comm {f : X → Y → E} (hf : Pleasant (fun z : X × Y ↦ f z.1 z.2)) :
    avg μ (fun x ↦ avg ν (f x)) = avg ν (fun y ↦ avg μ (fun x ↦ f x y)) :=
  (avg_prod hf).symm.trans (avg_prod_symm hf)

end fubini

section inequalities
variable {μ : Measure X} [Nice μ] {f g : X → ℝ}

theorem avg_nonneg (hf : Pleasant f) (h : ∀ x, 0 ≤ f x) : 0 ≤ avg μ f := by
  rw [avg_eq hf.integrable]
  exact integral_nonneg h

theorem avg_mono_ae (hf : Pleasant f) (hg : Pleasant g)
    (h : ∀ᵐ x ∂μ, f x ≤ g x) : avg μ f ≤ avg μ g := by
  rw [avg_eq hf.integrable, avg_eq hg.integrable]
  exact integral_mono_ae hf.integrable hg.integrable h

theorem avg_mono (hf : Pleasant f) (hg : Pleasant g)
    (h : ∀ x, f x ≤ g x) : avg μ f ≤ avg μ g :=
  avg_mono_ae hf hg (Filter.Eventually.of_forall h)

theorem norm_avg_le {f : X → E} (hf : Pleasant f) :
    ‖avg μ f‖ ≤ avg μ (fun x ↦ ‖f x‖) := by
  rw [avg_eq hf.integrable, avg_eq hf.norm.integrable]
  exact norm_integral_le_integral_norm _

theorem abs_avg_le (hf : Pleasant f) : |avg μ f| ≤ avg μ (fun x ↦ |f x|) :=
  norm_avg_le hf

theorem avg_sq_le_mul {h : X → ℝ} (hf : Pleasant f) (hg : Pleasant g) (hh : Pleasant h)
    (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hle : ∀ x, f x ^ 2 ≤ g x * h x) :
    avg μ f ^ 2 ≤ avg μ g * avg μ h := by
  suffices discrim (avg μ g) (2*avg μ f) (avg μ h) ≤ 0 by
    unfold discrim at this; linarith
  refine discrim_le_zero fun t ↦ ?_
  suffices 0 ≤ avg μ (fun x ↦ g x * (t*t) + 2*f x * t + h x) by
    simpa only [avg_pull] using this
  refine avg_nonneg (by fun_prop) fun x ↦ ?_
  rcases (hg0 x).eq_or_lt with hx | hx
  · have hfx : f x = 0 := by
      have := hle x
      rw [← hx] at this
      nlinarith
    rw [← hx,hfx]
    simpa using hh0 x
  · apply nonneg_of_mul_nonneg_right _ hx
    linarith [sq_nonneg (t*g x + f x), hle x]

theorem avg_cs (hf : Pleasant f) (hg : Pleasant g) :
    avg μ (fun x ↦ f x * g x) ^ 2 ≤
      avg μ (fun x ↦ f x ^ 2) * avg μ (fun x ↦ g x ^ 2) :=
  avg_sq_le_mul (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) (fun _ ↦ (mul_pow ..).le)

variable [IsProbabilityMeasure μ]

theorem avg_sq_le (hf : Pleasant f) :
    avg μ f ^ 2 ≤ avg μ (fun x ↦ f x ^ 2) := by
  simpa [avg_const] using avg_cs (μ := μ) hf (Pleasant.const 1)

theorem norm_avg_sq_le {f : X → E} (hf : Pleasant f) :
    ‖avg μ f‖ ^ 2 ≤ avg μ (fun x ↦ ‖f x‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_avg_le hf) 2).trans (avg_sq_le hf.norm)

theorem avg_le (hf : Pleasant f) {c : ℝ} (h : ∀ x, f x ≤ c) : avg μ f ≤ c :=
  (avg_mono hf (Pleasant.const _) h).trans_eq (avg_const ..)

theorem le_avg (hf : Pleasant f) {c : ℝ} (h : ∀ x, c ≤ f x) : c ≤ avg μ f :=
  (avg_const μ c).symm.trans_le (avg_mono (Pleasant.const _) hf h)

theorem exists_le_avg (hf : Pleasant f) : ∃ x, f x ≤ avg μ f := by
  rw [avg_eq hf.integrable]
  exact exists_le_integral hf.integrable

end inequalities

end
end OAI.NumberTheory.BSD.RADCOM.Gauss
