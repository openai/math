module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SplitMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermBasic

/-! # Split samples: horizon and selection -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

variable {G C : Type} [Group G] [TopologicalSpace G] [Group C] [TopologicalSpace C]
variable {α : Type*} [HasPrimeEvals α] {P : α}

open Split

/-- Split sample on an open subgroup with projected motion. -/
def Sample.split (s : Sample P G) (H : OpenSubgroup G) (φ : H →ₜ* C) :
    Sample P C where
  h p := proj H φ ∘ s.h p
  sel p := (s.h p ⁻¹' (H : Set G)) ∩ s.sel p

variable (H : OpenSubgroup G) (φ : H →ₜ* C)
variable {s : Sample P G}

lemma Sample.split_uses : (s.split H φ).uses ⊆ s.uses :=
  fun _ h => ⟨_, h.choose_spec.2⟩

variable [IsTopologicalGroup G] [CompactSpace G]

lemma ReturnGerm.theta_split [CompactSpace C] [T2Space C] (γ : ReturnGerm P) :
    γ.theta (s.split H φ) = send H φ (γ.theta s) :=
  tendsto_nhds_unique (γ.tendsto_theta _) (((continuous_send H φ).tendsto _).comp (γ.tendsto_theta s))

lemma ReturnGerm.selected_split (γ : ReturnGerm P) :
    γ.Selected (s.split H φ) ↔ γ.Selected s ∧ (γ.theta s).2 ∈ H := by
  have hl := (continuous_snd.tendsto _).comp (γ.tendsto_theta s)
  constructor
  · intro h
    exact ⟨h.mono fun _ hi => hi.2,
      H.isClosed.mem_of_tendsto hl (h.mono fun _ hi => hi.1)⟩
  · rintro ⟨h, hz⟩
    exact (hl.eventually (H.isOpen.mem_nhds hz)).and h

namespace Sample

lemma IsMeasurable.integral_law {K : Type} [MeasurableSpace K] {u : Sample P K}
    (hu : u.IsMeasurable) {m : ℝ} (hm : 0 ≤ m) (p) {f : K → ℝ} (hf : Measurable f) :
    ∫ g, f g ∂u.law m p = m * ∫ ω in u.sel p, f (u.h p ω) ∂pLaw P p := by
  rw [hu.law_eq_smul_map, integral_smul_measure, ENNReal.toReal_ofReal hm, smul_eq_mul,
    integral_map (hu.measurable_h p).aemeasurable hf.aestronglyMeasurable]

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace C] [BorelSpace C]

omit [CompactSpace G] in
lemma IsMeasurable.split (hs : s.IsMeasurable) : (s.split H φ).IsMeasurable where
  measurable_h p := (continuous_proj H φ).measurable.comp (hs.measurable_h p)
  measurable_sel p := (hs.measurable_h p H.isOpen.measurableSet).inter (hs.measurable_sel p)

omit [CompactSpace G] in
lemma IsMeasurable.sum_split (hs : s.IsMeasurable) {m : ℝ} (hm : 0 ≤ m)
    {f : TimeGroup C → ℝ} (hf : Continuous f) :
    horizonSum ((s.split H φ).law (m * H.index)) f =
      horizonSum (s.law m) (liftTest H φ f) := by
  suffices ∀ p t, ∫ g, f (t, g) ∂(s.split H φ).law (m * H.index) p =
      ∫ g, liftTest H φ f (t, g) ∂s.law m p by
    funext y
    exact tsum_congr fun p => congrArg (deltaPrime p * ·) (this p _)
  intro p t
  rw [(hs.split H φ).integral_law (mul_nonneg hm (Nat.cast_nonneg _)), hs.integral_law hm,
    mul_assoc, ← integral_const_mul]
  · have he : (fun ω => liftTest H φ f (t, s.h p ω)) =
        (s.h p ⁻¹' (H : Set G)).indicator (fun ω => H.index * f (t, (s.split H φ).h p ω)) := by
      funext ω
      by_cases h : ω ∈ s.h p ⁻¹' (H : Set G)
      · rw [Set.indicator_of_mem h]
        exact liftTest_pos H φ f h
      · rw [Set.indicator_of_notMem h]
        exact liftTest_neg H φ f h
    rw [he, integral_indicator, Measure.restrict_restrict]
    · rfl
    all_goals exact hs.measurable_h p H.isOpen.measurableSet
  · exact ((continuous_liftTest H φ hf).comp (continuous_const.prodMk continuous_id)).measurable
  · exact (hf.comp (continuous_const.prodMk continuous_id)).measurable

variable [IsTopologicalGroup C] [CompactSpace C] {m : ℝ}

lemma IsHorizon.split (hs : s.IsHorizon m) (hφ : Function.Surjective φ) :
    (s.split H φ).IsHorizon (m * H.index) where
  toIsMeasurable := hs.toIsMeasurable.split H φ
  pos := mul_pos hs.pos (zero_lt_one.trans_le (one_le_index H))
  horizon f hf hc := by
    rw [hs.toIsMeasurable.sum_split H φ hs.pos.le hf,
      ← integral_liftTest H φ hφ hf.measurable]
    exact hs.horizon _ (continuous_liftTest H φ hf)
      (signal_liftTest H φ (.of_continuous hf hc)).hasCompactSupport

lemma Valid.split {R : Arith} {P : PrimePlaces R} {s : Sample P G}
    (hs : s.Valid m) (hφ : Function.Surjective φ) :
    (s.split H φ).Valid (m * H.index) where
  toIsHorizon := hs.toIsHorizon.split H φ hφ
  places := hs.places.mono (split_uses H φ)

end Sample

end OAI.NumberTheory.Langlands.ArithmeticIntersections
