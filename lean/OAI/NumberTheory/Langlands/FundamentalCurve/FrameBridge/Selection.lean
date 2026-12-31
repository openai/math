module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Event selectors for a weak ultralimit

Choose representatives of arbitrary measurable events in the ultralimit
of measure algebras. Keep actual continuity sets fixed.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open MeasureTheory Set Filter
open scoped symmDiff Topology

variable {I Y : Type} [MetricSpace Y] [MeasurableSpace Y]

/-- Continuity sets, a generating algebra of cells. -/
def cells (ν : Measure Y) : Set (Set Y) :=
  {E | MeasurableSet E ∧ ν (frontier E) = 0}

/-- Outer-ultrafilter representatives of events. -/
structure Selection (U : UFrame I) (μ : I → Measure Y) where
  law : Measure Y
  send : Set Y → I → Set Y
  probability : IsProbabilityMeasure law
  meas {E : Set Y} : MeasurableSet E → ∀ i, MeasurableSet (send E i)
  tendsto {E : Set Y} : MeasurableSet E →
    Tendsto (fun i => (μ i).real (send E i)) U.f (𝓝 (law.real E))
  inter {E F : Set Y} : MeasurableSet E → MeasurableSet F →
    Tendsto (fun i => (μ i).real (send (E ∩ F) i ∆ (send E i ∩ send F i))) U.f (𝓝 0)
  compl {E : Set Y} : MeasurableSet E →
    Tendsto (fun i => (μ i).real (send Eᶜ i ∆ (send E i)ᶜ)) U.f (𝓝 0)
  fixed {E : Set Y} : E ∈ cells law → ∀ i, send E i = E

open TopologicalSpace

variable {ν : Measure Y} {E F : Set Y}

theorem cells_univ : univ ∈ cells ν := ⟨MeasurableSet.univ, by simp⟩

theorem cells_inter (h : E ∈ cells ν) (h' : F ∈ cells ν) : E ∩ F ∈ cells ν :=
  ⟨h.1.inter h'.1, null_frontier_inter h.2 h'.2⟩

theorem cells_compl (h : E ∈ cells ν) : Eᶜ ∈ cells ν :=
  ⟨h.1.compl, by rw [frontier_compl]; exact h.2⟩

private theorem cells_ring : IsSetRing (cells ν) where
  empty_mem := ⟨MeasurableSet.empty, by simp⟩
  union_mem _ _ h h' := by
    simpa only [compl_inter, compl_compl] using cells_compl (cells_inter (cells_compl h) (cells_compl h'))
  sdiff_mem _ _ h h' := cells_inter h (cells_compl h')

private theorem cells_diff (h : E ∈ cells ν) (h' : F ∈ cells ν) : E ∆ F ∈ cells ν :=
  cells_ring.union_mem (cells_ring.sdiff_mem h h') (cells_ring.sdiff_mem h' h)

section gen

variable [BorelSpace Y] [IsFiniteMeasure ν]

theorem cells_basis : IsTopologicalBasis {E | E ∈ cells ν ∧ IsOpen E} := by
  apply isTopologicalBasis_of_isOpen_of_nhds (fun E h => h.2)
  intro y s ys so
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (so.mem_nhds ys)
  obtain ⟨r, hr, h⟩ := exists_null_frontier_thickening ν {y} hε
  rw [Metric.thickening_singleton] at h
  exact ⟨_, ⟨⟨Metric.isOpen_ball.measurableSet, h⟩, Metric.isOpen_ball⟩,
    Metric.mem_ball_self hr.1, (Metric.ball_subset_ball hr.2.le).trans he⟩

variable [SecondCountableTopology Y]

theorem cells_generate : ‹MeasurableSpace Y› = MeasurableSpace.generateFrom (cells ν) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ h => h.1)
  refine le_of_eq_of_le BorelSpace.measurable_eq ?_
  rw [(cells_basis (ν := ν)).borel_eq_generateFrom]
  exact MeasurableSpace.generateFrom_mono fun _ h => h.1

private theorem approx_cell (he : MeasurableSet E) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ∈ cells ν, ν.real (E ∆ A) < ε := by
  obtain ⟨A, ha, h⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := ν) cells_ring ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr cells_univ, by simp⟩
    (cells_generate (ν := ν)) he (ENNReal.ofReal_pos.mpr hε)
  exact ⟨A, ha, by rw [symmDiff_comm]; exact ENNReal.toReal_lt_of_lt_ofReal h⟩

end gen

private def Represents (U : UFrame I) (μ : I → Measure Y) (ν : Measure Y)
    (e : I → Set Y) (E : Set Y) : Prop :=
  (∀ i, MeasurableSet (e i)) ∧ ∀ ε : ℝ, 0 < ε →
    ∃ A ∈ cells ν, ν.real (E ∆ A) < ε ∧ ∀ᶠ i in U.f, (μ i).real (e i ∆ A) < ε

variable {U : UFrame I} {μ : I → Measure Y} {e f : I → Set Y}

private theorem rep_cell (h : E ∈ cells ν) : Represents U μ ν (fun _ => E) E :=
  ⟨fun _ => h.1, fun ε hε => ⟨E, h, by simpa, Eventually.of_forall (fun _ => by simpa)⟩⟩

private theorem Represents.compl (he : Represents U μ ν e E) :
    Represents U μ ν (fun i => (e i)ᶜ) Eᶜ := by
  refine ⟨fun i => (he.1 i).compl, fun ε hε => ?_⟩
  obtain ⟨A, ha, h, h'⟩ := he.2 ε hε
  exact ⟨Aᶜ, cells_compl ha, by simpa using h, by simpa using h'⟩

variable [IsFiniteMeasure ν]

omit [MetricSpace Y] in
private theorem bound {E F A B : Set Y} {ε : ℝ}
    (h : ν.real (E ∆ A) < ε / 2) (k : ν.real (F ∆ B) < ε / 2) :
    ν.real ((E ∩ F) ∆ (A ∩ B)) < ε := by
  have sub : ((E ∩ F) ∆ (A ∩ B)) ⊆ (E ∆ A) ∪ (F ∆ B) := by
    simp only [symmDiff_def, sup_eq_union]
    tauto_set
  refine (measureReal_mono sub).trans_lt ((measureReal_union_le _ _).trans_lt ?_)
  simpa using add_lt_add h k

variable [∀ i, IsFiniteMeasure (μ i)]

private theorem Represents.inter (h : Represents U μ ν e E) (k : Represents U μ ν f F) :
    Represents U μ ν (fun i => e i ∩ f i) (E ∩ F) := by
  refine ⟨fun i => (h.1 i).inter (k.1 i), fun ε hε => ?_⟩
  obtain ⟨A, hA, ha, ha'⟩ := h.2 _ (half_pos hε)
  obtain ⟨B, hB, hb, hb'⟩ := k.2 _ (half_pos hε)
  exact ⟨_, cells_inter hA hB, bound ha hb, (ha'.and hb').mono (fun i hs => bound hs.1 hs.2)⟩

private theorem Represents.diff (h : Represents U μ ν e E) (k : Represents U μ ν f F) :
    Represents U μ ν (fun i => e i ∆ f i) (E ∆ F) := by
  simpa only [compl_inter, compl_union, compl_compl] using!
    ((h.inter k.compl).compl.inter (k.inter h.compl).compl).compl

section limit

variable (ht : ∀ C ∈ cells ν, Tendsto (fun i => (μ i).real C) U.f (𝓝 (ν.real C)))
include ht

private theorem Represents.tendsto (h : Represents U μ ν e E) (he : MeasurableSet E) :
    Tendsto (fun i => (μ i).real (e i)) U.f (𝓝 (ν.real E)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨A, hA, ha, ha'⟩ := h.2 (ε / 3) (by positivity)
  filter_upwards [ha', Metric.tendsto_nhds.mp (ht A hA) (ε / 3) (by positivity)] with i hi hi'
  have d (ρ : Measure Y) [IsFiniteMeasure ρ] (s : Set Y) (hs : MeasurableSet s) :
      dist (ρ.real s) (ρ.real A) ≤ ρ.real (s ∆ A) :=
    abs_measureReal_sub_le_measureReal_symmDiff hs.nullMeasurableSet hA.1.nullMeasurableSet
  refine (dist_triangle4 _ ((μ i).real A) (ν.real A) _).trans_lt ?_
  rw [dist_comm (ν.real A)]
  linarith [d ν E he, d (μ i) (e i) (h.1 i)]

variable [BorelSpace Y] [SecondCountableTopology Y] [U.CI]

omit [∀ i, IsFiniteMeasure (μ i)] in
private theorem rep_exists (he : MeasurableSet E) : ∃ e, Represents U μ ν e E := by
  classical
  obtain ⟨u, hu, hp, ht'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose A hA h using fun n => approx_cell (ν := ν) he (hp n)
  let P i (n : ℕ) := ∀ k ∈ Finset.Iic n, (μ i).real (A n ∆ A k) < 2 * u k
  have ev (n : ℕ) : ∀ᶠ i in U.f, P i n := by
    unfold P
    apply (Finset.eventually_all _).mpr
    intro k hk
    refine (ht _ (cells_diff (hA n) (hA k))).eventually (gt_mem_nhds ?_)
    refine (measureReal_symmDiff_le (t := E) _).trans_lt ?_
    rw [symmDiff_comm (A n), two_mul]
    exact add_lt_add ((h n).trans_le (hu.antitone (Finset.mem_Iic.mp hk))) (h k)
  obtain ⟨g, hg⟩ := UFrame.CI.exists_tendsto U
  let k i := Nat.findGreatest (P i) (g i)
  refine ⟨fun i => A (k i), fun i => (hA _).1, fun ε hp => ?_⟩
  obtain ⟨n, hn⟩ := (ht'.eventually (gt_mem_nhds (half_pos hp))).exists
  refine ⟨_, hA n, (h n).trans (hn.trans (half_lt_self hp)), ?_⟩
  filter_upwards [hg.eventually (eventually_ge_atTop n), ev n] with i hi hp
  have hk : P i (k i) := Nat.findGreatest_spec hi hp
  exact (hk n (Finset.mem_Iic.mpr (Nat.le_findGreatest hi hp))).trans (by linarith)

private theorem selection_exists (hp : IsProbabilityMeasure ν) :
    ∃ s : Selection U μ, s.law = ν := by
  have aux (E : Set Y) : ∃ e, (MeasurableSet E → Represents U μ ν e E)
      ∧ (E ∈ cells ν → ∀ i, e i = E) := by
    by_cases he : E ∈ cells ν
    · exact ⟨_, fun _ => rep_cell he, fun _ _ => rfl⟩
    simp only [he, false_implies, and_true]
    by_cases h : MeasurableSet E
    · simpa [h] using rep_exists ht h
    · exact ⟨fun _ => ∅, fun hf => (h hf).elim⟩
  choose f hf h using aux
  exact ⟨{
    law := ν
    send := f
    probability := hp
    meas := fun e => (hf _ e).1
    tendsto := fun e => (hf _ e).tendsto ht e
    inter := by
      intro E F e d
      simpa using ((hf _ (e.inter d)).diff ((hf _ e).inter (hf _ d))).tendsto ht (by simp)
    compl := by
      intro E e
      simpa using ((hf _ e.compl).diff (hf _ e).compl).tendsto ht (by simp)
    fixed := h _
  }, rfl⟩

end limit

theorem Selection.exists (U : UFrame I) [U.CI] [BorelSpace Y] [SecondCountableTopology Y]
    (μ : I → Measure Y) [∀ i, IsProbabilityMeasure (μ i)]
    {K : Set Y} (hK : IsCompact K) (hk : ∀ i, ∀ᵐ y ∂μ i, y ∈ K) :
    ∃ s : Selection U μ, ∀ᵐ y ∂s.law, y ∈ K := by
  let K' : Set (ProbabilityMeasure Y) := {q | q Kᶜ = 0}
  have h : IsCompact K' := by
    simpa [K'] using
      isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le tendsto_const_nhds
        (fun _ => hK) (.inl inferInstance)
  let p (i : I) : ProbabilityMeasure Y := ⟨μ i, inferInstance⟩
  have hp (i) : p i ∈ K' := ((p i).null_iff_toMeasure_null _).mpr (hk i)
  obtain ⟨q, hq, ht⟩ := h.ultrafilter_le_nhds' (U.ultra.map p)
    (show p ⁻¹' K' ∈ U.f from mem_of_superset univ_mem (fun i _ => hp i))
  have conv : Tendsto p U.f (𝓝 q) := ht
  obtain ⟨s, hs⟩ := selection_exists (μ := μ) (ν := q) (U := U)
    (fun C hc => (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
        conv hc.2))
    (by infer_instance)
  exact ⟨s, by rw [hs]; exact (q.null_iff_toMeasure_null _).mp hq⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
