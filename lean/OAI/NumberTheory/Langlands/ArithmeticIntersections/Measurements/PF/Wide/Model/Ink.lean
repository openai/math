module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Geometry
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Ink: leakage cost density

Upper envelope of possible leakage tariffs, with a small positive slack.
Right-continuity of the integral.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Model

open MeasureTheory Filter
open scoped Topology

variable {I J W : Type}

def sign (q : Plane) := if q.im < 0 then false else true

variable (m : Model I J W) (i : I) (t : Bool → J → ℝ)

/-- Could have to pay tariff of clause `j` (with slack `d`). -/
def wet (d : ℝ) (j : J) : Set Plane :=
  m.aperture i d ∩ {q | m.clause i j q ≤ m.head i q + d} ∩
  ⋂ k, ({q | m.g q ≤ m.clause i k q + d} ∪ {q | rates t j q ≤ rates t k q})

def wash (d : ℝ) (q : Plane) : ℝ :=
  ⨆ j, (m.wet i t d j).indicator (rates t j) q

lemma mem_wet {q d j} :
    q ∈ m.wet i t d j ↔
      q ∈ m.aperture i d ∧ m.clause i j q ≤ m.head i q + d ∧
      ∀ k, m.clause i k q + d < m.g q → rates t j q ≤ rates t k q := by
  simp [wet, and_assoc, imp_iff_not_or]

lemma wet_zero : m.wet i t 0 = m.zone i t := by
  ext
  simp [mem_wet,zone,aperture]

lemma wash_zero : m.wash i t 0 = m.ink i t := by
  funext q; simp only [wash,ink,wet_zero]

lemma measurable_rates (j) : Measurable (rates t j) := by
  have e : rates t j = fun q => if q.im < 0 then t false j else t true j := by
    funext q; unfold rates; split <;> rfl
  rw [e]
  exact Measurable.ite (measurableSet_lt Complex.measurable_im measurable_const)
    measurable_const measurable_const

variable [Finite J]

lemma le_wash {q d j} (h : q ∈ m.wet i t d j) :
    rates t j q ≤ m.wash i t d q :=
  (Set.indicator_of_mem h (rates t j)).ge.trans
    (le_ciSup (Finite.bddAbove_range (fun k => (m.wet i t d k).indicator (rates t k) q)) j)

lemma le_ink {q j} (h : q ∈ m.zone i t j) : rates t j q ≤ m.ink i t q := by
  rw [← wash_zero]
  exact m.le_wash i t (by rwa [wet_zero])

private lemma right_wash (q) : ∀ᶠ d in 𝓝[≥] (0:ℝ), m.wash i t d q = m.ink i t q := by
  have e (a b : ℝ) : ∀ᶠ d in 𝓝[≥] (0:ℝ), a ≤ b+d ↔ a ≤ b+0 := by
    rw [add_zero]
    rcases le_or_gt a b with h|h
    · filter_upwards [self_mem_nhdsWithin] with d (hd : 0 ≤ d) using by constructor <;> intros <;> linarith
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (sub_pos.mpr h))] with d hd using by constructor <;> intros <;> linarith
  rw [← wash_zero]
  filter_upwards [e (m.g q) (m.head i q),
    eventually_all.mpr (fun j => e (m.clause i j q) (m.head i q)),
    eventually_all.mpr (fun k => e (m.g q) (m.clause i k q))]
    with d h1 h2 h3
  classical
  refine iSup_congr fun j => ?_
  simp only [wet,Set.indicator, Set.mem_inter_iff, aperture, Set.mem_union,
    Set.mem_iInter, Set.mem_ofPred_eq, h1,h2,h3]

section Nonempty

variable [Nonempty J]

lemma wash_nonneg (ht : ∀ s j, 0 ≤ t s j) (d q) :
    0 ≤ m.wash i t d q := by
  unfold wash
  let j := Classical.ofNonempty (α := J)
  exact le_ciSup_of_le (Finite.bddAbove_range _) j
    (Set.indicator_nonneg (fun q _ => show 0 ≤ rates t j q from ht _ _) q)

lemma ink_nonneg (ht : ∀ s j, 0 ≤ t s j) (q) :
    0 ≤ m.ink i t q := by rw [← wash_zero]; exact m.wash_nonneg i t ht ..

omit [Finite J] in
lemma wash_le {d q c} (hc : 0 ≤ c)
    (h : ∀ j, q ∈ m.wet i t d j → rates t j q ≤ c) :
    m.wash i t d q ≤ c := by
  refine ciSup_le fun j => ?_
  rw [Set.indicator]
  split; exact h j ‹_›
  exact hc

omit [Finite J] in
lemma ink_le {q c} (hc : 0 ≤ c)
    (h : ∀ j, q ∈ m.zone i t j → rates t j q ≤ c) :
    m.ink i t q ≤ c := by
  rw [← wash_zero]
  exact m.wash_le i t hc (by rwa [wet_zero])

end Nonempty

variable [Finite W] [Nonempty W]

lemma measurableSet_wet (d j) : MeasurableSet (m.wet i t d j) :=
  (((m.measurableSet_aperture ..).inter (measurableSet_le
    (m.continuous_clause ..).measurable ((m.continuous_head ..).add
      continuous_const).measurable))).inter
    (MeasurableSet.iInter fun _ => (measurableSet_le m.continuous_g.measurable
      ((m.continuous_clause ..).add continuous_const).measurable).union
        (measurableSet_le (measurable_rates ..) (measurable_rates ..)))

variable [Nonempty J]

omit [Nonempty J] in
lemma measurable_wash (d) : Measurable (m.wash i t d) :=
  Measurable.iSup fun j =>
    (measurable_rates t j).indicator (m.measurableSet_wet ..)

private lemma wash_dom (ht : ∀ s j, 0 ≤ t s j) {d : ℝ} (hd : m.h i + d < 0) :
    ∃ g : Plane → ℝ, Integrable g (Λ Plane) ∧
      ∀ d', d' ≤ d → ∀ q, ‖m.wash i t d' q‖ ≤ g q := by
  obtain ⟨B,hB⟩ := Finite.bddAbove_range (Function.uncurry t)
  refine ⟨(m.aperture i d).indicator (fun _ => max B 0),
    (integrable_indicator_iff (m.measurableSet_aperture ..)).mpr
      (integrableOn_const (m.aperture_lt hd).ne),
    fun d' le q => ?_⟩
  rw [Real.norm_of_nonneg (m.wash_nonneg i t ht ..)]
  apply m.wash_le _ _ (Set.indicator_nonneg (fun _ _ => le_max_right B 0) q)
  intro j hj
  have h := ((m.mem_wet ..).mp hj).1
  rw [Set.indicator_of_mem (show q ∈ m.aperture i d from
    le_trans (show m.g q ≤ _ from h) (add_le_add_right le _))]
  exact le_max_of_le_left (hB (Set.mem_range_self (sign q,j)))

lemma integrable_wash (ht : ∀ s j, 0 ≤ t s j) {d : ℝ} (hd : m.h i + d < 0) :
    Integrable (m.wash i t d) (Λ Plane) := by
  obtain ⟨g,hg,h⟩ := m.wash_dom i t ht hd
  exact hg.mono' (m.measurable_wash ..).aestronglyMeasurable (Eventually.of_forall (h _ le_rfl))

lemma integrable_ink (ht : ∀ s j, 0 ≤ t s j) (hi : m.h i < 0) :
    Integrable (m.ink i t) (Λ Plane) := by
  rw [← wash_zero]; exact m.integrable_wash i t ht (by simpa using hi)

lemma tendsto_wash (ht : ∀ s j, 0 ≤ t s j) (hi : m.h i < 0) :
    Tendsto (fun d => ∫ q, m.wash i t d q ∂Λ Plane)
      (𝓝[≥] (0:ℝ)) (𝓝 (m.leakage i t)) := by
  obtain ⟨d,h1,h2⟩ := exists_between (neg_pos.mpr hi)
  obtain ⟨g,hg,h⟩ := m.wash_dom i t ht (show m.h i + d < 0 by linarith)
  refine tendsto_integral_filter_of_dominated_convergence g
    (Eventually.of_forall fun _ => (m.measurable_wash ..).aestronglyMeasurable) ?_ hg
    (Eventually.of_forall fun q => tendsto_nhds_of_eventually_eq (m.right_wash i t q))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds h1)] with d hd
  exact Eventually.of_forall (h _ hd.le)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Model
