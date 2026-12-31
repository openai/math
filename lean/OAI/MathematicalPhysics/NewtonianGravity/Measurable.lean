module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import OAI.MathematicalPhysics.NewtonianGravity.FlowDefs

/-!
# Measurability with a variable time endpoint

General utilities for destination statistics in Paper I §1.1, §2, etc.
The arguments reduce eventual bounds on ordinary arcs to rational-time tests.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity
public section

open Set Filter
open scoped Topology ENNReal

private def below (T : ℝ≥0∞) (t : ℝ) : Prop := T = ⊤ ∨ t < T.toReal

private lemma eventually_closed_iff {Y : Type*} [TopologicalSpace Y]
    {f : ℝ → Y} {T : ℝ≥0∞} {s : Set Y} (hs : IsClosed s)
    (hc : ∀ᶠ t in endFilter T, ContinuousAt f t) :
    (∀ᶠ t in endFilter T, f t ∈ s) ↔ ∃ a : ℚ, below T a ∧
      ∀ b : ℚ, (a : ℝ) < b → below T b → f b ∈ s := by
  constructor
  · intro h
    unfold endFilter at h
    split at h
    · rename_i hT
      obtain ⟨x, hx⟩ := eventually_atTop.1 h
      obtain ⟨a, ha⟩ := exists_rat_gt x
      exact ⟨a, .inl hT, fun _ hb _ ↦ hx _ (ha.trans hb).le⟩
    · rename_i hT
      obtain ⟨x, hx, H⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h
      obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show x < _ from hx)
      exact ⟨a, .inr ha', fun _ hb hb' ↦ H ⟨ha.trans hb, Or.resolve_left hb' hT⟩⟩
  · rintro ⟨a, ha, H⟩
    have ev : ∀ᶠ t in endFilter T, (a : ℝ) < t ∧ below T t := by
      unfold endFilter
      split
      · rename_i hT
        exact (eventually_gt_atTop _).mono fun _ ht ↦ ⟨ht, .inl hT⟩
      · rename_i hT
        apply mem_nhdsLT_iff_exists_Ioo_subset.2
        exact ⟨a, Or.resolve_left ha hT, fun _ ht ↦ ⟨ht.1, .inr ht.2⟩⟩
    refine (ev.and hc).mono ?_
    rintro t ⟨⟨ht, ht'⟩, hft⟩
    have hlt : ∀ᶠ y in 𝓝 t, below T y := by
      rcases ht' with ht' | ht'
      · exact Eventually.of_forall (fun _ ↦ .inl ht')
      · exact (gt_mem_nhds ht').mono fun _ h ↦ .inr h
    refine hs.mem_of_frequently_of_tendsto
      ((mem_closure_iff_frequently.1 (Rat.denseRange_cast t)).mp ?_) hft
    refine ((lt_mem_nhds ht).and hlt).mono ?_
    rintro _ ⟨h, h'⟩ ⟨b, rfl⟩
    exact H b h h'

variable {X : Type*} [MeasurableSpace X]

private lemma mex {ι : Sort*} [Countable ι] {p : X → ι → Prop}
    (h : ∀ i, MeasurableSet {x | p x i}) : MeasurableSet {x | ∃ i, p x i} := by
  rw [ofPred_exists]; exact MeasurableSet.iUnion h

private lemma mall {ι : Sort*} [Countable ι] {p : X → ι → Prop}
    (h : ∀ i, MeasurableSet {x | p x i}) : MeasurableSet {x | ∀ i, p x i} := by
  rw [ofPred_forall]; exact MeasurableSet.iInter h

private lemma mand {p q : X → Prop} (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x}) :
    MeasurableSet {x | p x ∧ q x} := hp.inter hq

/-- Eventual membership in a closed set such as an upper or lower bound. -/
lemma measurableSet_eventually_end
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {T : X → ℝ≥0∞} {f : X → ℝ → Y} (hT : Measurable T)
    (hm : ∀ t, Measurable (f · t)) (hc : ∀ x, ∀ᶠ t in endFilter (T x), ContinuousAt (f x) t)
    {s : Set Y} (hs : IsClosed s) : MeasurableSet {x | ∀ᶠ t in endFilter (T x), f x t ∈ s} := by
  have hb (t : ℝ) : MeasurableSet {x | below (T x) t} :=
    (measurableSet_eq_fun hT measurable_const).union (measurableSet_lt measurable_const hT.ennreal_toReal)
  simp only [eventually_closed_iff hs (hc _)]
  exact mex fun a ↦ mand (hb a) (mall fun b ↦
    .imp (.const _) (.imp (hb b) (hs.measurableSet.preimage (hm b))))

section
variable {Y : Type*} [TopologicalSpace Y] [CompleteLinearOrder Y] [OrderTopology Y]
  [SecondCountableTopology Y] [DenselyOrdered Y] [MeasurableSpace Y] [BorelSpace Y]
  {T : X → ℝ≥0∞} {f : X → ℝ → Y}

/-- The limsup at a variable endpoint (e.g. of an `EReal`-valued function). -/
lemma measurable_limsup_end (hT : Measurable T) (hm : ∀ t, Measurable (f · t))
    (hc : ∀ x, ∀ᶠ t in endFilter (T x), ContinuousAt (f x) t) :
    Measurable (fun x ↦ limsup (f x) (endFilter (T x))) := by
  obtain ⟨s, hsc, hs⟩ := TopologicalSpace.exists_countable_dense Y
  have := hsc.to_subtype
  apply measurable_of_Iio
  intro a
  have : MeasurableSet {x | ∃ b : s, (b : Y) < a ∧
      ∀ᶠ t in endFilter (T x), f x t ≤ b} :=
    mex fun b ↦ mand (.const _) (measurableSet_eventually_end hT hm hc isClosed_Iic)
  refine this.congr (Set.ext fun x ↦ ⟨?_, ?_⟩)
  · rintro ⟨b, h, hb⟩
    exact (limsup_le_of_le (h := hb)).trans_lt h
  · intro (h : _ < _)
    obtain ⟨b, hb, h', h''⟩ := hs.exists_between h
    exact ⟨⟨b, hb⟩, h'', (eventually_lt_of_limsup_lt h').mono fun _ hb ↦ hb.le⟩

lemma measurable_liminf_end (hT : Measurable T) (hm : ∀ t, Measurable (f · t))
    (hc : ∀ x, ∀ᶠ t in endFilter (T x), ContinuousAt (f x) t) :
    Measurable (fun x ↦ liminf (f x) (endFilter (T x))) :=
  measurable_limsup_end (Y := Yᵒᵈ) (f := f) hT hm hc

end

end
end OAI.MathematicalPhysics.NewtonianGravity
