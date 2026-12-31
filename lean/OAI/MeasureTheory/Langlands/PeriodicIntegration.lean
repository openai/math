module

public import OAI.NumberTheory.Langlands.HaarDefs

/-!
# Invariant integration of periodic functions

For a cocompact subgroup `Γ ≤ G`, `IsPeriod Γ μ` expresses right invariance of a
probability measure on `G` against continuous left-`Γ`-periodic test functions. We
have uniqueness on these functions in locally compact groups. This will allow
composing periods, e.g. integrating first over a normal subgroup.
-/

@[expose] public section
namespace OAI.MeasureTheory.Langlands
open _root_.MeasureTheory MeasureTheory.Measure Topology Filter
open scoped Pointwise

variable {G : Type*} [Group G] {Γ : Subgroup G}

/-- Left invariance under `Γ`. -/
def LeftPeriodic (Γ : Subgroup G) {E : Type*} (f : G → E) : Prop :=
  ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x

theorem LeftPeriodic.mul_right {E : Type*} {f : G → E} (hf : LeftPeriodic Γ f) (y : G) :
    LeftPeriodic Γ (fun x => f (x * y)) := fun γ h x => by
  dsimp only
  rw [mul_assoc, hf γ h]

variable [TopologicalSpace G] [MeasurableSpace G] {μ ν : Measure G}

structure IsPeriod (Γ : Subgroup G) (μ : Measure G) : Prop where
  prob : IsProbabilityMeasure μ
  reps : ∃ K : Set G, IsCompact K ∧ ∀ x, ∃ γ ∈ Γ, γ * x ∈ K
  invariant {f : G → ℂ} : Continuous f → LeftPeriodic Γ f → ∀ y,
    ∫ x, f (x * y) ∂μ = ∫ x, f x ∂μ

namespace IsPeriod

theorem mono (h : IsPeriod Γ μ) {Δ : Subgroup G} (le : Γ ≤ Δ) : IsPeriod Δ μ where
  prob := h.prob
  reps := by
    obtain ⟨K, hK, hr⟩ := h.reps
    refine ⟨K, hK, fun x => ?_⟩
    obtain ⟨γ, hg, hx⟩ := hr x
    exact ⟨γ, le hg, hx⟩
  invariant hf hfp := h.invariant hf fun γ hg => hfp γ (le hg)

/-! ## Bounds and continuity -/

theorem upper (h : IsPeriod Γ μ) {f : G → ℝ}
    (hf : Continuous f) (hp : LeftPeriodic Γ f) : ∃ c, ∀ x, f x ≤ c := by
  obtain ⟨K, hK, hr⟩ := h.reps
  obtain ⟨c,hc⟩ := (hK.image hf).bddAbove
  refine ⟨c, fun x => ?_⟩
  obtain ⟨γ, hg, hx⟩ := hr x
  rw [← hp γ hg]
  exact hc (Set.mem_image_of_mem _ hx)

theorem eventually_upper (h : IsPeriod Γ μ) {A : Type*} [TopologicalSpace A] {f : A → G → ℝ}
    (hf : Continuous (Function.uncurry f)) (hp : ∀ a, LeftPeriodic Γ (f a))
    {a : A} {c : ℝ} (ha : ∀ x, f a x < c) :
    ∀ᶠ b in 𝓝 a, ∀ x, f b x < c := by
  obtain ⟨K, hK, hr⟩ := h.reps
  have hs : ∀ᶠ b in 𝓝 a, ∀ x ∈ K, f b x < c :=
    hK.eventually_forall_of_forall_eventually fun x _ =>
      hf.continuousAt.eventually (gt_mem_nhds (ha x))
  filter_upwards [hs] with b hb x
  obtain ⟨γ, hg, hx⟩ := hr x
  rw [← hp b γ hg]
  exact hb _ hx

theorem bound (h : IsPeriod Γ μ) {f : G → ℂ}
    (hf : Continuous f) (hp : LeftPeriodic Γ f) : ∃ c, ∀ x, ‖f x‖ ≤ c :=
  h.upper hf.norm fun γ hg x => congrArg _ (hp γ hg x)

theorem bounded_integral (h : IsPeriod Γ μ) {f : G → ℂ} {c : ℝ} (hf : ∀ x, ‖f x‖ ≤ c) :
    ‖∫ x, f x ∂μ‖ ≤ c := by
  have := h.prob
  exact (norm_integral_le_of_norm_le_const (.of_forall hf)).trans (by simp)

variable [BorelSpace G]

theorem integrable_norm_periodic (h : IsPeriod Γ μ) {f : G → ℂ}
    (hf : Continuous f) (hp : LeftPeriodic Γ (fun x => ‖f x‖)) : Integrable f μ := by
  have := h.prob
  obtain ⟨c,hc⟩ := h.upper hf.norm hp
  exact Integrable.of_bound hf.aestronglyMeasurable c (.of_forall hc)

theorem integrable (h : IsPeriod Γ μ) {f : G → ℂ}
    (hf : Continuous f) (hp : LeftPeriodic Γ f) : Integrable f μ :=
  h.integrable_norm_periodic hf fun γ hg x => congrArg _ (hp γ hg x)

omit [BorelSpace G] in
theorem continuous_dist_periodic (h : IsPeriod Γ μ)
    {A : Type*} [TopologicalSpace A] {f : A → G → ℂ}
    (hf : Continuous (Function.uncurry f))
    (hi : ∀ a, Integrable (f a) μ)
    (hp : ∀ a b, LeftPeriodic Γ (fun x => dist (f a x) (f b x))) :
    Continuous (fun a => ∫ x, f a x ∂μ) := by
  refine continuous_iff_continuousAt.mpr fun a => Metric.tendsto_nhds.mpr fun ε he => ?_
  have hc : Continuous (Function.uncurry fun b x => dist (f b x) (f a x)) :=
    hf.dist (hf.comp (continuous_const.prodMk continuous_snd))
  have hl : ∀ x, dist (f a x) (f a x) < ε / 2 := by intro x; rw [dist_self]; positivity
  filter_upwards [h.eventually_upper hc (fun _ => hp _ _) hl] with b hb
  rw [dist_eq_norm, ← integral_sub (hi b) (hi a)]
  refine (h.bounded_integral (c := ε/2) (fun x => ?_)).trans_lt (half_lt_self he)
  rw [← dist_eq_norm]
  exact (hb x).le

theorem continuous (h : IsPeriod Γ μ)
    {A : Type*} [TopologicalSpace A] {f : A → G → ℂ}
    (hf : Continuous (Function.uncurry f)) (hp : ∀ a, LeftPeriodic Γ (f a)) :
    Continuous (fun a => ∫ x, f a x ∂μ) :=
  h.continuous_dist_periodic hf
    (fun a => h.integrable (hf.comp (continuous_const.prodMk continuous_id)) (hp a))
    (fun a b γ hg x => by dsimp only; rw [hp a γ hg, hp b γ hg])

/-! ## Uniqueness

Doeblin-style smoothing. Averaging over right translations is a contraction
for the sup norm on periodic functions, preserving both period integrals.
Averaging against Haar on a sufficiently big compact is uniformly
contracting modulo constants, since the kernels have a common positive part.
-/

open TopologicalSpace

variable [SecondCountableTopology G] [IsTopologicalGroup G]

private theorem average (h : IsPeriod Γ μ) {f : G → ℂ}
    (hf : Continuous f) (hp : LeftPeriodic Γ f) (m : Measure G) [IsFiniteMeasure m] (z : ℂ) :
    ∫ x, ((∫ y, f (x * y) ∂m) - z) ∂μ =
      m.real Set.univ • (∫ x, f x ∂μ) - z := by
  have := h.prob
  obtain ⟨c,hc⟩ := h.bound hf hp
  have hi : Integrable (Function.uncurry fun x y => f (x * y)) (μ.prod m) :=
    Integrable.of_bound (hf.comp continuous_mul).aestronglyMeasurable
      c (.of_forall fun _ => hc _)
  have hi' : Integrable (fun x => ∫ y, f (x*y) ∂m) μ := hi.integral_prod_left
  rw [integral_sub hi' (integrable_const _), integral_integral_swap hi]
  simp only [h.invariant hf hp, integral_const, probReal_univ, one_smul]

variable [LocallyCompactSpace G] [T2Space G]

private theorem contract (h : IsPeriod Γ μ) (h' : IsPeriod Γ ν) :
    ∃ a b : ℝ, 0 ≤ b ∧ b < a ∧
    ∀ (f : G → ℂ) (c : ℝ), Continuous f → LeftPeriodic Γ f → (∀ x, ‖f x‖ ≤ c) →
    ∃ g : G → ℂ, Continuous g ∧ LeftPeriodic Γ g ∧ (∀ x, ‖g x‖ ≤ c * b) ∧
      ((∫ x, g x ∂μ) - ∫ x, g x ∂ν) = a • ((∫ x, f x ∂μ) - ∫ x, f x ∂ν) := by
  obtain ⟨K,hK,hr⟩ := h.reps
  obtain ⟨U,hU,hu⟩ := exists_compact_mem_nhds (1 : G)
  let m : Measure G := haar
  have : m.IsHaarMeasure := inferInstanceAs ((haar : Measure G).IsHaarMeasure)
  let W := U ∪ K⁻¹ * U
  have hW : IsCompact W := hU.union (hK.inv.mul hU)
  have hw : m W < ⊤ := hW.measure_lt_top
  have : IsFiniteMeasure (m.restrict W) := ⟨by simpa⟩
  have hpos : 0 < m.real U :=
    ENNReal.toReal_pos (measure_pos_of_mem_nhds m hu).ne' hU.measure_lt_top.ne
  refine ⟨m.real W, m.real W - m.real U, sub_nonneg.mpr (measureReal_mono Set.subset_union_left hw.ne),
    sub_lt_self _ hpos, fun f c hf hp hc => ?_⟩
  let g x := (∫ y in W, f (x * y) ∂m) - ∫ y in U, f y ∂m
  have hgp : LeftPeriodic Γ g := by
    intro γ hg x
    simp only [g, mul_assoc, hp γ hg]
  refine ⟨g, Continuous.sub ?_ continuous_const, hgp, ?_, ?_⟩
  · exact continuous_of_dominated
      (fun x => (hf.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (fun _ => .of_forall fun _ => hc _) (integrable_const c)
      (.of_forall fun _ => hf.comp (continuous_id.mul continuous_const))
  · intro x
    obtain ⟨γ,hγ,hx⟩ := hr x
    rw [← hgp γ hγ]
    let k := γ * x
    change ‖(∫ y in W, f (k * y) ∂m) - ∫ y in U, f y ∂m‖ ≤ _
    have hk := measurePreserving_mul_left m k
    let V := (k * ·) ⁻¹' U
    have hv : MeasurableSet V := hU.measurableSet.preimage hk.measurable
    have hvw : V ⊆ W := fun y hy => Or.inr ⟨k⁻¹, Set.inv_mem_inv.mpr hx, k*y, hy,
      inv_mul_cancel_left _ _⟩
    have hvol : m.real V = m.real U :=
      congrArg ENNReal.toReal (hk.measure_preimage hU.measurableSet.nullMeasurableSet)
    have hi : IntegrableOn (fun y => f (k * y)) W m :=
      Integrable.of_bound (hf.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
        c (.of_forall fun _ => hc _)
    rw [← hk.setIntegral_preimage_emb (Homeomorph.mulLeft k).measurableEmbedding f U,
      ← setIntegral_sdiff hv hi hvw, ← hvol, ← measureReal_sdiff hvw hv hw.ne]
    exact norm_setIntegral_le_of_norm_le_const
      ((measure_mono Set.sdiff_subset).trans_lt hw) (fun _ _ => hc _)
  · unfold g
    rw [h.average hf hp, h'.average hf hp, sub_sub_sub_cancel_right, ← smul_sub]
    simp [Measure.real]

/-- Two invariant probabilities agree on periodic functions. -/
theorem unique (h : IsPeriod Γ μ) (h' : IsPeriod Γ ν) {f : G → ℂ}
    (hf : Continuous f) (hp : LeftPeriodic Γ f) :
    ∫ x, f x ∂μ = ∫ x, f x ∂ν := by
  obtain ⟨a,b,hb,hba,step⟩ := h.contract h'
  have ha := hb.trans_lt hba
  have est (n : ℕ) {c : ℝ} (hc : ∀ x, ‖f x‖ ≤ c) :
      ‖(∫ x, f x ∂μ) - ∫ x, f x ∂ν‖ ≤ 2 * c * (b/a)^n := by
    induction n generalizing f c with
    | zero =>
      rw [pow_zero, mul_one, two_mul]
      exact (norm_sub_le ..).trans (add_le_add (h.bounded_integral hc) (h'.bounded_integral hc))
    | succ n ih =>
      obtain ⟨g,hg,hp',hc',e⟩ := step _ _ hf hp hc
      specialize ih hg hp' hc'
      rw [e, norm_smul, Real.norm_of_nonneg ha.le] at ih
      rw [← mul_le_mul_iff_right₀ ha]
      refine ih.trans (le_of_eq ?_)
      rw [pow_succ, ← mul_assoc _ _ (b/a), mul_left_comm a, mul_div_cancel₀ _ ha.ne']
      ring
  obtain ⟨c,hc⟩ := h.bound hf hp
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb ha.le)
    ((div_lt_one ha).mpr hba)).const_mul (2*c)
  rw [mul_zero] at ht
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  exact ge_of_tendsto ht (.of_forall fun n => est n hc)

end IsPeriod
end OAI.MeasureTheory.Langlands
