module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Induction
public import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Extending projectors from a generating algebra of events
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter MeasureTheory Set
open scoped ENNReal Topology
open scoped Classical

open scoped RankedRing symmDiff

namespace Label
variable {R S : Type*} [Ring R] [MetricSpace R] [Ring S] [MetricSpace S]
  {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]



open MeasurableSpace

/-- Proposed event assignment (values outside A irrelevant). -/
structure OnGen (A : Set (Set α)) (e : Set α → R) : Prop where
  alg : IsSetAlgebra A
  gen : generateFrom A = ‹MeasurableSpace α›
  top : e univ = 1
  compl {s} : s ∈ A → e sᶜ = 1 - e s
  inter {s t} : s ∈ A → t ∈ A → e (s ∩ t) = e s * e t

namespace OnGen

variable {A : Set (Set α)} {e : Set α → R}
variable (h : OnGen A e)
include h
section
omit [MetricSpace R]

variable {s t : Set α}

lemma bot : e ∅ = 0 := by
  rw [← compl_univ, h.compl h.alg.univ_mem, h.top, sub_self]

lemma idem (hs : s ∈ A) : IsIdempotentElem (e s) :=
  (h.inter hs hs).symm.trans (congrArg e (inter_self _))

lemma orth (hs : s ∈ A) (ht : t ∈ A) (hd : Disjoint s t) : e s * e t = 0 := by
  rw [← h.inter hs ht, hd.inter_eq, h.bot]

lemma union (hs : s ∈ A) (ht : t ∈ A) (hd : Disjoint s t) : e (s ∪ t) = e s + e t := by
  have a := h.alg.compl_mem hs
  have b := h.alg.compl_mem ht
  rw [← compl_compl (s ∪ t), compl_union, h.compl (h.alg.inter_mem a b), h.inter a b,
    h.compl hs, h.compl ht, sub_mul, one_mul, mul_sub, mul_one, h.orth hs ht hd]
  abel

lemma sdiff (hs : s ∈ A) (ht : t ∈ A) : e (s \ t) = e s - e (s ∩ t) := by
  rw [sdiff_eq, h.inter hs (h.alg.compl_mem ht), h.compl ht, mul_sub, mul_one, h.inter hs ht]

end
variable {s t : Set α}
variable [RankedRing R]

lemma dist_eq (hs : s ∈ A) (ht : t ∈ A) : dist (e s) (e t) = rr (e (s ∆ t)) := by
  have a := h.alg.sdiff_mem hs ht
  have b := h.alg.sdiff_mem ht hs
  have d : Disjoint (s \ t) (t \ s) := disjoint_left.2 fun _ ha hb ↦ ha.2 hb.1
  have u : e (s ∆ t) = e (s \ t) + e (t \ s) := h.union a b d
  rw [u, rr_add_eq_rr_sub (h.idem a) (h.idem b) (h.orth a b d) (h.orth b a d.symm),
    h.sdiff hs ht, h.sdiff ht hs, inter_comm s t, sub_sub_sub_cancel_right, rr_sub_eq_dist]

lemma exists_measure
    (hc : ∀ s : ℕ → Set α, (∀ i, s i ∈ A) → Antitone s → (⋂ i, s i) = ∅ →
      Tendsto (fun i ↦ e (s i)) atTop (𝓝 0)) :
    ∃ μ : Measure α, ∀ s ∈ A, μ s = ENNReal.ofReal (rr (e s)) := by
  have ha := h.alg.isSetRing
  let m := ha.addContent_of_union (fun s ↦ ENNReal.ofReal (rr (e s)))
    (by simp [h.bot])
    (fun hs ht hd ↦ by
      rw [h.union hs ht hd, rr_add_of_orthogonal (h.idem hs) (h.idem ht)
        (h.orth hs ht hd) (h.orth ht hs hd.symm),
        ENNReal.ofReal_add (rr_nonneg _) (rr_nonneg _)])
  have hm : m.IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum ha (fun _ h₁ ↦
      addContent_iUnion_eq_sum_of_tendsto_zero ha m
        (fun _ _ ↦ ENNReal.ofReal_ne_top) ?_ h₁)
    intro s hs ha he
    have ht := (ENNReal.continuous_ofReal.tendsto _).comp
      ((continuous_rr.tendsto _).comp (hc s hs ha he))
    rw [rr_zero, ENNReal.ofReal_zero] at ht
    exact ht
  exact ⟨_, fun _ hs ↦ m.measure_eq ha.isSetSemiring h.gen.symm hm hs⟩

end OnGen

section Measured

private lemma denseEq {δ γ : Type*} [TopologicalSpace δ] [TopologicalSpace γ] [T2Space γ]
    {d : Set δ} (hd : Dense d) {f g : δ → γ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ d, f x = g x) (x : δ) : f x = g x :=
  closure_minimal (t := {x | f x = g x}) (fun x hx ↦ h x hx) (isClosed_eq hf hg) (hd x)

variable {μ : Measure α}

private def mc (s : MeasuredSets μ) : MeasuredSets μ := ⟨s.1ᶜ, s.2.compl⟩
private def mi (s t : MeasuredSets μ) : MeasuredSets μ := ⟨s.1 ∩ t.1, s.2.inter t.2⟩

private lemma cont_mc : Continuous (mc (μ := μ)) := by
  refine (LipschitzWith.of_edist_le fun s t ↦ ?_).continuous
  change μ (s.1ᶜ ∆ t.1ᶜ) ≤ μ (s.1 ∆ t.1)
  exact measure_mono (by grind)

private lemma cont_mi : Continuous (Function.uncurry (mi (μ := μ))) := by
  refine LipschitzWith.continuous (K := 1 + 1) (.uncurry ?_ ?_)
  · exact fun z ↦ .of_edist_le fun s t ↦ show μ ((s.1 ∩ z.1) ∆ (t.1 ∩ z.1)) ≤ μ (s.1 ∆ t.1)
      from measure_mono (by grind)
  · exact fun z ↦ .of_edist_le fun s t ↦ show μ ((z.1 ∩ s.1) ∆ (z.1 ∩ t.1)) ≤ μ (s.1 ∆ t.1)
      from measure_mono (by grind)

end Measured

namespace OnGen
variable {A : Set (Set α)} {e : Set α → R}
variable (h : OnGen A e)
include h

omit [MetricSpace R] in
lemma meas {s} (hs : s ∈ A) : MeasurableSet s := by
  rw [← h.gen]
  exact GenerateMeasurable.basic _ hs

omit [MetricSpace R] in
private lemma dense (μ : Measure α) [IsFiniteMeasure μ] :
    Dense {s : MeasuredSets μ | s.1 ∈ A} := by
  rw [EMetric.dense_iff]
  intro s r hr
  obtain ⟨t, ht, hd⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := μ) h.alg.isSetRing
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr h.alg.univ_mem, by simp⟩
    h.gen.symm s.2 hr
  exact ⟨⟨t, h.meas ht⟩, hd, ht⟩

variable [RankedRing R]

private lemma exists_continuous [CompleteSpace R]
    (μ : Measure α) [IsFiniteMeasure μ]
    (hm : ∀ s ∈ A, μ s = ENNReal.ofReal (rr (e s))) :
    ∃ f : MeasuredSets μ → R, Continuous f ∧ (∀ s, s.1 ∈ A → f s = e s.1) := by
  let d := {s : MeasuredSets μ | s.1 ∈ A}
  let f : d → R := fun s ↦ e s.val.1
  have hl : LipschitzWith 1 f := by
    refine .of_edist_le fun s t ↦ ?_
    rw [edist_dist]
    change ENNReal.ofReal (dist (e _) (e _)) ≤ μ (s.val.1 ∆ t.val.1)
    rw [h.dist_eq s.property t.property, hm]
    exact h.alg.union_mem (h.alg.sdiff_mem s.property t.property) (h.alg.sdiff_mem t.property s.property)
  have hd : Dense d := h.dense μ
  exact ⟨_, (hd.uniformContinuous_extend hl.uniformContinuous).continuous,
    fun s hs ↦ hd.extend_eq hl.continuous ⟨s, hs⟩⟩

lemma exists_of_law [CompleteSpace R] (μ : Measure α)
    (hm : ∀ s ∈ A, μ s = ENNReal.ofReal (rr (e s))) :
    ∃ L : Label R α, L.law = μ ∧ ∀ s ∈ A, L.event s = e s := by
  have : IsFiniteMeasure μ := ⟨(hm _ h.alg.univ_mem).trans_lt ENNReal.ofReal_lt_top⟩
  have hd := h.dense μ
  obtain ⟨f, cf, ef⟩ := h.exists_continuous μ hm
  have fc (s) : f (mc s) = 1 - f s :=
    denseEq hd (cf.comp cont_mc) (continuous_const.sub cf)
      (fun t ht ↦ (ef _ (h.alg.compl_mem ht)).trans
        ((h.compl ht).trans (congrArg (1 - ·) (ef t ht).symm))) s
  have fi (s t) : f (mi s t) = f s * f t :=
    denseEq (hd.prod hd) (cf.comp cont_mi) ((cf.comp continuous_fst).mul (cf.comp continuous_snd))
      (fun z hz ↦ (ef _ (h.alg.inter_mem hz.1 hz.2)).trans
        ((h.inter hz.1 hz.2).trans (congrArg₂ (· * ·) (ef z.1 hz.1).symm (ef z.2 hz.2).symm))) (s, t)
  have fm (s : MeasuredSets μ) : μ s.1 = ENNReal.ofReal (rr (f s)) :=
    denseEq hd MeasuredSets.continuous_measure
      (ENNReal.continuous_ofReal.comp (continuous_rr.comp cf))
      (fun t ht ↦ (hm _ ht).trans (congrArg (fun x ↦ ENNReal.ofReal (rr x)) (ef t ht).symm)) s
  let L : Label R α := {
    event := fun s ↦ if hs : MeasurableSet s then f ⟨s, hs⟩ else 0
    law := μ
    event_univ := by rw [dite_eq_left .univ]; exact (ef _ h.alg.univ_mem).trans h.top
    event_compl := fun hs ↦ by rw [dite_eq_left hs.compl, dite_eq_left hs]; exact fc ⟨_, hs⟩
    event_inter := fun hs ht ↦ by
      rw [dite_eq_left (hs.inter ht), dite_eq_left hs, dite_eq_left ht]; exact fi ⟨_, hs⟩ ⟨_, ht⟩
    event_nonmeas := fun hs ↦ dite_eq_right hs
    law_apply := fun hs ↦ by rw [dite_eq_left hs]; exact fm ⟨_, hs⟩ }
  exact ⟨L, rfl, fun s hs ↦ by simp only [L, dite_eq_left (h.meas hs)]; exact ef _ hs⟩

lemma exists_of_cont [CompleteSpace R]
    (hc : ∀ s : ℕ → Set α, (∀ i, s i ∈ A) → Antitone s → (⋂ i, s i) = ∅ →
      Tendsto (fun i ↦ e (s i)) atTop (𝓝 0)) :
    ∃ L : Label R α, ∀ s ∈ A, L.event s = e s := by
  obtain ⟨μ, hm⟩ := h.exists_measure hc
  obtain ⟨L, -, hl⟩ := h.exists_of_law μ hm
  exact ⟨L, hl⟩

end OnGen

/-- Construct a label from a Boolean hom on events, continuous from above at empty. -/
lemma exists_of_event [RankedRing R] (e : Set α → R) (h1 : e univ = 1)
    (hc : ∀ {s}, MeasurableSet s → e sᶜ = 1 - e s)
    (hi : ∀ {s t}, MeasurableSet s → MeasurableSet t → e (s ∩ t) = e s * e t)
    (hz : ∀ s : ℕ → Set α, (∀ i, MeasurableSet (s i)) → Antitone s → (⋂ i, s i) = ∅ →
      Tendsto (fun i ↦ e (s i)) atTop (𝓝 0)) :
    ∃ L : Label R α, ∀ s, MeasurableSet s → L.event s = e s := by
  have h : OnGen {s | MeasurableSet s} e :=
    ⟨⟨MeasurableSet.empty, fun _ h ↦ MeasurableSet.compl h,
      fun _ _ h k ↦ MeasurableSet.union h k⟩, generateFrom_measurableSet, h1, hc, hi⟩
  obtain ⟨μ, hm⟩ := h.exists_measure hz
  exact ⟨ofEvent e μ h1 hc hi (fun hs ↦ hm _ hs), fun _ hs ↦ event_ofEvent hs⟩

end Label
end OAI.NumberTheory.BSD.RADCOM
