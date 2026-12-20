module

public import OAI.NumberTheory.BSD.C11.B.Noise
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Smooth-noise expectation and its derivatives
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C10.Noise

open Filter MeasureTheory
open scoped Topology

variable {ι : Type} [Fintype ι] (N : Noise)

lemma support_radius_prod :
    ∀ᵐ (x : ι → Θ) ∂N.prod ι, ∀ i, |(x i : ℝ)| ≤ N.radius :=
  ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ => N.law) i).quasiMeasurePreserving.ae N.support_radius

lemma score_memLp_prod (i : ι) :
    MemLp (fun x => N.score (x i)) 2 (N.prod ι) :=
  N.score_memLp.comp_measurePreserving (measurePreserving_eval (fun _ => N.law) i)

lemma integrable_score_prod (i : ι) :
    Integrable (fun x => N.score (x i)) (N.prod ι) :=
  (N.score_memLp_prod i).integrable (by norm_num)

lemma integrable_weightTwo (i j : ι) :
    Integrable (weightTwo N.score N.accel i j) (N.prod ι) := by
  classical
  unfold weightTwo
  by_cases h : i = j
  · simp only [h, ↓reduceIte]
    exact (measurePreserving_eval (fun _ => N.law) j).integrable_comp_of_integrable
      N.accel_integrable
  · simp only [h, ↓reduceIte]
    exact (N.score_memLp_prod i).integrable_mul (N.score_memLp_prod j)

section Compact
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ}

/-- Compact sample: a continuous factor preserves integrability. -/
lemma integrable_weight_cont (hw : Integrable w μ) {f : Ω → ℝ} (hf : Continuous f) :
    Integrable (fun x => w x * f x) μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact hw.mul_bdd hf.aestronglyMeasurable (.of_forall fun x => hC x trivial)

omit [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] in
lemma abs_integral_weight_mul_le (hw : Integrable w μ) {f : Ω → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) :
    |∫ x, w x * f x ∂μ| ≤ (∫ x, |w x| ∂μ) * C := by
  rw [← Real.norm_eq_abs, ← integral_mul_const]
  exact norm_integral_le_of_norm_le (hw.abs.mul_const C)
    (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _))

lemma tendsto_integral_weight_mul {α : Type*} {l : Filter α} (hw : Integrable w μ)
    {f : α → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ᶠ a in l, Continuous (f a)) (h : TendstoUniformly f g l) :
    Tendsto (fun a => ∫ x, w x * f a x ∂μ) l (𝓝 (∫ x, w x * g x ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hg := h.continuous hf.frequently
  let W := ∫ x, |w x| ∂μ
  have hw0 : 0 ≤ W := integral_nonneg fun _ => abs_nonneg _
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < ε / (W + 1) := by positivity
  filter_upwards [hf, Metric.tendstoUniformly_iff.mp h _ hδ] with a hfa ha
  rw [Real.dist_eq, ← integral_sub (integrable_weight_cont hw hfa)
    (integrable_weight_cont hw hg)]
  simp_rw [← mul_sub]
  apply lt_of_le_of_lt (abs_integral_weight_mul_le hw
    (show ∀ x, |f a x - g x| ≤ ε / (W + 1) from fun x => by
      rw [← Real.dist_eq, dist_comm]
      exact (ha x).le))
  change W * _ < _
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  rw [mul_add, mul_one, mul_comm W]
  exact lt_add_of_pos_right _ hε

lemma continuousAt_integral_weight_mul {α : Type*} [TopologicalSpace α] {a : α}
    (hw : Integrable w μ) {f : α → Ω → ℝ}
    (hf : ∀ᶠ b in 𝓝 a, ∀ x, ContinuousAt (Function.uncurry f) (b, x)) :
    ContinuousAt (fun b => ∫ x, w x * f b x ∂μ) a := by
  have hf' : ∀ᶠ b in 𝓝 a, Continuous (f b) :=
    hf.mono fun b hb => continuous_iff_continuousAt.mpr fun x =>
      (hb x).comp (f := fun y => (b, y)) (continuous_const.prodMk continuous_id).continuousAt
  refine tendsto_integral_weight_mul hw hf' (Metric.tendstoUniformly_iff.mpr fun ε hε => ?_)
  refine (isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun b x => dist (f a x) (f b x) < ε) ?_).mono fun b hb y => hb y trivial
  intro x _
  exact ((hf'.self_of_nhds.comp continuous_snd).continuousAt.dist
    (hf.self_of_nhds x)).eventually (gt_mem_nhds (by simpa using hε))

end Compact

lemma abs_E_le {f : (ι → Θ) → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) :
    |N.E f| ≤ C := by
  simpa [E] using abs_integral_weight_mul_le (integrable_const (μ := N.prod ι) (1 : ℝ)) h

lemma tendsto_E {α : Type*} {l : Filter α}
    {f : α → (ι → Θ) → ℝ} {g : (ι → Θ) → ℝ}
    (hf : ∀ᶠ a in l, Continuous (f a)) (h : TendstoUniformly f g l) :
    Tendsto (fun a => N.E (f a)) l (𝓝 (N.E g)) := by
  simpa [E] using tendsto_integral_weight_mul (integrable_const (μ := N.prod ι) (1 : ℝ)) hf h

lemma continuousAt_E {α : Type*} [TopologicalSpace α] {a : α}
    {f : α → (ι → Θ) → ℝ}
    (hf : ∀ᶠ b in 𝓝 a, ∀ x, ContinuousAt (Function.uncurry f) (b, x)) :
    ContinuousAt (fun b => N.E (f b)) a := by
  simpa [E] using continuousAt_integral_weight_mul (integrable_const (μ := N.prod ι) (1 : ℝ)) hf

lemma abs_D_le (i : ι) {f : (ι → Θ) → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) :
    |N.D i f| ≤ (N.E fun x => |N.score (x i)|) * C :=
  abs_integral_weight_mul_le (N.integrable_score_prod i) h

lemma abs_D_sub_le (i : ι) {f g : (ι → Θ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    {C : ℝ} (h : ∀ x, |f x - g x| ≤ C) :
    |N.D i f - N.D i g| ≤ (N.E fun x => |N.score (x i)|) * C := by
  have iw := N.integrable_score_prod i
  unfold D E
  rw [← integral_sub (integrable_weight_cont iw hf) (integrable_weight_cont iw hg)]
  simp_rw [← mul_sub]
  exact N.abs_D_le i (f := fun x => f x - g x) h

lemma tendsto_D (i : ι) {α : Type*} {l : Filter α}
    {f : α → (ι → Θ) → ℝ} {g : (ι → Θ) → ℝ}
    (hf : ∀ᶠ a in l, Continuous (f a)) (h : TendstoUniformly f g l) :
    Tendsto (fun a => N.D i (f a)) l (𝓝 (N.D i g)) :=
  tendsto_integral_weight_mul (N.integrable_score_prod i) hf h

lemma continuousAt_D (i : ι) {α : Type*} [TopologicalSpace α] {a : α}
    {f : α → (ι → Θ) → ℝ}
    (hf : ∀ᶠ b in 𝓝 a, ∀ x, ContinuousAt (Function.uncurry f) (b, x)) :
    ContinuousAt (fun b => N.D i (f b)) a :=
  continuousAt_integral_weight_mul (N.integrable_score_prod i) hf

lemma abs_DD_le (i j : ι) {f : (ι → Θ) → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) :
    |N.DD i j f| ≤ (N.E fun x => |weightTwo N.score N.accel i j x|) * C :=
  abs_integral_weight_mul_le (N.integrable_weightTwo i j) h

lemma tendsto_DD (i j : ι) {α : Type*} {l : Filter α}
    {f : α → (ι → Θ) → ℝ} {g : (ι → Θ) → ℝ}
    (hf : ∀ᶠ a in l, Continuous (f a)) (h : TendstoUniformly f g l) :
    Tendsto (fun a => N.DD i j (f a)) l (𝓝 (N.DD i j g)) :=
  tendsto_integral_weight_mul (N.integrable_weightTwo i j) hf h

lemma continuousAt_DD (i j : ι) {α : Type*} [TopologicalSpace α] {a : α}
    {f : α → (ι → Θ) → ℝ}
    (hf : ∀ᶠ b in 𝓝 a, ∀ x, ContinuousAt (Function.uncurry f) (b, x)) :
    ContinuousAt (fun b => N.DD i j (f b)) a :=
  continuousAt_integral_weight_mul (N.integrable_weightTwo i j) hf

section Direction

variable {X : Type*} [AddCommGroup X] [Module ℝ X]
  [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]

/-- Move by the noise in each listed direction. -/
@[expose] def point (v : ι → X) (x : X) (θ : ι → Θ) : X :=
  x + ∑ i, (θ i : ℝ) • v i

@[expose] def jitter (v : ι → X) (f : X → ℝ) (x : X) (θ : ι → Θ) : ℝ :=
  f (point v x θ)

lemma continuous_point (v : ι → X) : Continuous (Function.uncurry (point v)) := by
  unfold Function.uncurry point
  fun_prop

variable {x : X} {v : ι → X} {f : X → ℝ}

lemma continuous_jitter (hf : ∀ θ, ContinuousAt f (point v x θ)) :
    Continuous (jitter v f x) :=
  continuous_iff_continuousAt.mpr fun θ =>
    (hf θ).comp ((continuous_point v).comp (continuous_const.prodMk continuous_id)).continuousAt

omit [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] in
lemma point_shifted {i : ι} {t : ℝ} {θ η : ι → Θ} (h : Shifted i t θ η) (x : X) (v : ι → X) :
    point v (x + t • v i) θ = point v x η := by
  classical
  unfold point
  have H (j : ι) : (η j : ℝ) = (θ j : ℝ) + if j = i then t else 0 := by
    split
    · subst j; exact h.1
    · rw [h.2 j ‹_›, add_zero]
  simp_rw [H, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib]
  simp [add_assoc, add_comm]

lemma hasDerivAt_E_jitter (i : ι) (hf : ∀ θ, ContinuousAt f (point v x θ)) :
    HasDerivAt (fun t : ℝ => N.E (jitter v f (x + t • v i)))
      (N.D i (jitter v f x)) 0 := by
  simpa using N.hasDerivAt_E i (fun t => jitter v f (x + t • v i))
    (by simpa using continuous_jitter hf)
    (.of_forall fun t θ η h => by simp [jitter, point_shifted h])

lemma hasDerivAt_D_jitter (i j : ι) (hf : ∀ θ, ContinuousAt f (point v x θ)) :
    HasDerivAt (fun t : ℝ => N.D j (jitter v f (x + t • v i)))
      (N.DD i j (jitter v f x)) 0 := by
  simpa using N.hasDerivAt_D i j (fun t => jitter v f (x + t • v i))
    (by simpa using continuous_jitter hf)
    (.of_forall fun t θ η h => by simp [jitter, point_shifted h])

lemma eventually_continuousAt_jitter
    (hf : ∀ θ, ∀ᶠ y in 𝓝 (point v x θ), ContinuousAt f y) :
    ∀ᶠ y in 𝓝 x, ∀ θ, ContinuousAt (Function.uncurry (jitter v f)) (y, θ) := by
  have H : ∀ᶠ y in 𝓝 x, ∀ θ ∈ Set.univ, ContinuousAt f (point v y θ) :=
    isCompact_univ.eventually_forall_of_forall_eventually fun θ _ =>
      (continuous_point v).continuousAt.eventually (hf θ)
  exact H.mono fun _ h θ => (h θ trivial).comp (f := Function.uncurry (point v))
    (continuous_point v).continuousAt

lemma continuousAt_E_jitter
    (hf : ∀ θ, ∀ᶠ y in 𝓝 (point v x θ), ContinuousAt f y) :
    ContinuousAt (fun y => N.E (jitter v f y)) x :=
  N.continuousAt_E (eventually_continuousAt_jitter hf)

lemma continuousAt_D_jitter (i : ι)
    (hf : ∀ θ, ∀ᶠ y in 𝓝 (point v x θ), ContinuousAt f y) :
    ContinuousAt (fun y => N.D i (jitter v f y)) x :=
  N.continuousAt_D i (eventually_continuousAt_jitter hf)

lemma continuousAt_DD_jitter (i j : ι)
    (hf : ∀ θ, ∀ᶠ y in 𝓝 (point v x θ), ContinuousAt f y) :
    ContinuousAt (fun y => N.DD i j (jitter v f y)) x :=
  N.continuousAt_DD i j (eventually_continuousAt_jitter hf)

end Direction

end OAI.NumberTheory.BSD.C10.Noise
