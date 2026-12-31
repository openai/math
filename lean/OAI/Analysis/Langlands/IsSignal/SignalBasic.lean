module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Signals

A signal is a bounded measurable function of compact support.
Use `IsSignal` to express this property on raw functions (not equivalence classes).
-/

@[expose] public section

open Set Function Filter MeasureTheory TopologicalSpace

namespace OAI.Analysis.Langlands

variable {X Y E F 𝕜 : Type*}
variable [TopologicalSpace X] [MeasurableSpace X]
variable [TopologicalSpace Y] [MeasurableSpace Y]

section Basic
variable [NormedAddCommGroup E] [MeasurableSpace E]

/-- Bounded measurable function of compact support. -/
structure IsSignal (f : X → E) : Prop where
  measurable : Measurable f
  hasCompactSupport : HasCompactSupport f
  bdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

namespace IsSignal
variable {f g : X → E}

theorem bdd_pos (hf : IsSignal f) : ∃ C > (0 : ℝ), ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, h⟩ := hf.bdd
  exact ⟨_, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun x ↦ (h x).trans (le_max_left ..)⟩

theorem zero : IsSignal (0 : X → E) :=
  ⟨measurable_const, .zero, 0, fun _ ↦ norm_zero.le⟩

theorem of_continuous [OpensMeasurableSpace X] [BorelSpace E]
    (hf : Continuous f) (hf' : HasCompactSupport f) : IsSignal f :=
  ⟨hf.measurable, hf', hf'.exists_bound_of_continuous hf⟩

theorem of_norm_le_norm (hf : IsSignal f) (hg : Measurable g) (hle : ∀ x, ‖g x‖ ≤ ‖f x‖) :
    IsSignal g where
  measurable := hg
  hasCompactSupport := hf.hasCompactSupport.mono fun x hx ↦
    norm_pos_iff.1 ((norm_pos_iff.2 hx).trans_le (hle x))
  bdd := hf.bdd.imp fun _ hb x ↦ (hle x).trans (hb x)

theorem indicator (hf : IsSignal f) {s : Set X} (hs : MeasurableSet s) :
    IsSignal (s.indicator f) :=
  of_norm_le_norm hf (hf.measurable.indicator hs) (norm_indicator_le_norm_self _)

theorem indicator_const (c : E) {s : Set X} (hs : MeasurableSet s)
    (hs' : IsCompact (closure s)) : IsSignal (s.indicator fun _ ↦ c) where
  measurable := measurable_const.indicator hs
  hasCompactSupport := hs'.of_isClosed_subset (isClosed_tsupport _)
    (closure_mono support_indicator_subset)
  bdd := ⟨‖c‖, norm_indicator_le_norm_self _⟩

theorem comp {φ : Y → X} (hf : IsSignal f) (hm : Measurable φ)
    (hs : HasCompactSupport (f ∘ φ)) : IsSignal (f ∘ φ) :=
  ⟨hf.measurable.comp hm, hs, hf.bdd.imp fun _ h _ ↦ h _⟩

theorem comp_homeomorph [OpensMeasurableSpace Y] [BorelSpace X] (hf : IsSignal f)
    (φ : Y ≃ₜ X) : IsSignal (f ∘ φ) :=
  hf.comp φ.continuous.measurable (hf.hasCompactSupport.comp_homeomorph φ)

theorem neg [MeasurableNeg E] (hf : IsSignal f) : IsSignal (-f) :=
  hf.of_norm_le_norm hf.measurable.neg (fun _ ↦ (norm_neg _).le)

theorem add [MeasurableAdd₂ E] (hf : IsSignal f) (hg : IsSignal g) : IsSignal (f + g) := by
  obtain ⟨C, h⟩ := hf.bdd
  obtain ⟨D, h'⟩ := hg.bdd
  exact ⟨hf.measurable.add hg.measurable, hf.hasCompactSupport.add hg.hasCompactSupport,
    C+D, fun x ↦ norm_add_le_of_le (h x) (h' x)⟩

theorem sub [MeasurableNeg E] [MeasurableAdd₂ E] (hf : IsSignal f) (hg : IsSignal g) :
    IsSignal (f - g) :=
  sub_eq_add_neg f g ▸ add hf hg.neg

theorem sum [MeasurableAdd₂ E] {ι : Type*} {s : Finset ι} {f : ι → X → E}
    (hf : ∀ i ∈ s, IsSignal (f i)) : IsSignal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert a s hs ih =>
    simp only [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert hs]
    exact hf.1.add (ih hf.2)

theorem const_smul [NormedField 𝕜] [NormedSpace 𝕜 E] [MeasurableConstSMul 𝕜 E]
    (hf : IsSignal f) (c : 𝕜) : IsSignal (c • f) := by
  obtain ⟨C, h⟩ := hf.bdd
  exact ⟨hf.measurable.const_smul c, hf.hasCompactSupport.comp_left (smul_zero _), ‖c‖ * C, fun x ↦
    (norm_smul_le ..).trans (mul_le_mul_of_nonneg_left (h x) (norm_nonneg _))⟩

variable [NormedAddCommGroup F] [MeasurableSpace F]

theorem prodMk {g : X → F} (hf : IsSignal f) (hg : IsSignal g) :
    IsSignal fun x ↦ (f x, g x) where
  measurable := hf.measurable.prodMk hg.measurable
  hasCompactSupport := by
    unfold HasCompactSupport tsupport
    rw [support_prodMk, closure_union]
    exact hf.hasCompactSupport.union hg.hasCompactSupport
  bdd := by
    obtain ⟨C, h⟩ := hf.bdd
    obtain ⟨D, h'⟩ := hg.bdd
    exact ⟨max C D, fun x ↦ max_le_max (h x) (h' x)⟩

variable [OpensMeasurableSpace E]

theorem norm (hf : IsSignal f) : IsSignal fun x ↦ ‖f x‖ :=
  ⟨hf.measurable.norm, hf.hasCompactSupport.norm, by simpa using hf.bdd⟩

theorem map [ProperSpace E] [BorelSpace F] (hf : IsSignal f) {g : E → F} (hg : Continuous g)
    (hg0 : g 0 = 0) : IsSignal (g ∘ f) where
  measurable := hg.measurable.comp hf.measurable
  hasCompactSupport := hf.hasCompactSupport.comp_left hg0
  bdd := by
    obtain ⟨C, h⟩ := hf.bdd
    obtain ⟨D, h'⟩ := (isCompact_closedBall (0 : E) C).exists_bound_of_continuousOn hg.continuousOn
    exact ⟨D, fun x ↦ h' _ (mem_closedBall_zero_iff.mpr (h x))⟩

theorem mapX [ProperSpace E] [BorelSpace F] [OpensMeasurableSpace X]
    (hf : IsSignal f) {g : X × E → F} (hg : Continuous g) (hg0 : ∀ x, g (x, 0) = 0) :
    IsSignal fun x ↦ g (x, f x) where
  measurable := hg.measurable.comp (measurable_id.prodMk hf.measurable)
  hasCompactSupport := hf.hasCompactSupport.mono fun x h hx ↦ h (by simp only [hx, hg0])
  bdd := by
    obtain ⟨C, h⟩ := hf.bdd
    have hc := hf.hasCompactSupport.prod (isCompact_closedBall (0 : E) C)
    obtain ⟨D, h'⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
    refine ⟨max D 0, fun x ↦ ?_⟩
    by_cases hx : f x = 0
    · rw [hx, hg0, norm_zero]
      exact le_max_right _ _
    · exact le_max_of_le_left (h' _ ⟨subset_tsupport _ hx, mem_closedBall_zero_iff.mpr (h x)⟩)

variable [SecondCountableTopology E] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

theorem memLp {p : ENNReal} (hf : IsSignal f) : MemLp f p μ := by
  obtain ⟨C, h⟩ := hf.bdd
  exact hf.hasCompactSupport.memLp_of_bound hf.measurable.aestronglyMeasurable C
    (Eventually.of_forall h)

theorem integrable (hf : IsSignal f) : Integrable f μ :=
  memLp_one_iff_integrable.mp hf.memLp

end IsSignal
end Basic

namespace IsSignal
variable {f g : X → ℝ}

theorem sup (hf : IsSignal f) (hg : IsSignal g) : IsSignal (f ⊔ g) :=
  (hf.prodMk hg).map (continuous_fst.max continuous_snd) (max_self _)

theorem inf (hf : IsSignal f) (hg : IsSignal g) : IsSignal (f ⊓ g) :=
  (hf.prodMk hg).map (continuous_fst.min continuous_snd) (min_self _)

variable [NormedRing 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [ProperSpace 𝕜]

theorem mul {f g : X → 𝕜} (hf : IsSignal f) (hg : IsSignal g) : IsSignal (f * g) :=
  (hf.prodMk hg).map (continuous_fst.mul continuous_snd) (zero_mul _)

theorem mul_continuous [OpensMeasurableSpace X] {f g : X → 𝕜} (hf : IsSignal f) (hg : Continuous g) :
    IsSignal (f * g) :=
  hf.mapX (continuous_snd.mul (hg.comp continuous_fst)) (fun _ ↦ zero_mul _)

theorem continuous_mul [OpensMeasurableSpace X] {f g : X → 𝕜} (hf : IsSignal f) (hg : Continuous g) :
    IsSignal (g * f) :=
  hf.mapX ((hg.comp continuous_fst).mul continuous_snd) (fun _ ↦ mul_zero _)

end IsSignal

end OAI.Analysis.Langlands
