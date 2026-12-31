module

import OAI.MathematicalPhysics.NewtonianGravity.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic

public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.Measurable
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Types of ends: disjointness and measurability

To test convergence (to some point of a closed set), test eventual containment in
closed balls of arbitrarily small radius centered in a countable dense subset. This
also handles a variable finite lifetime.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Mass

open Filter Topology

variable {ι : Type} [Fintype ι] {d : ℕ} {m : Mass ι} {s : Side} {z : Phase ι d}

lemma Normal.not_super (h : m.Normal s z) : ¬m.Super s z := by
  intro hs
  obtain ⟨v, hv⟩ := h.2.2
  apply not_tendsto_atTop_of_tendsto_nhds ((continuous_diameter.tendsto v).comp hv)
  refine hs.2.2.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => ?_)
  rw [Function.comp_apply, diameter_smul, abs_of_pos (inv_pos.mpr ht), div_eq_inv_mul]

lemma Collision.not_explosive (h : m.Collision s z) : ¬m.Explosive s z := by
  intro he
  obtain ⟨x, _, hx⟩ := h.2.2
  exact not_tendsto_atTop_of_tendsto_nhds ((continuous_diameter.tendsto x).comp hx) he.2.2

lemma Normal.not_anomalous (h : m.Normal s z) : ¬m.Anomalous s z :=
  fun ha => ha.elim h.not_super fun he => he.2.1 h.2.1

lemma Collision.not_anomalous (h : m.Collision s z) : ¬m.Anomalous s z :=
  fun ha => ha.elim (fun hs => h.2.1 hs.2.1) h.not_explosive

variable (m s)

section

open Set TopologicalSpace Metric
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {T : X → ℝ≥0∞}
variable {Y : Type*} [MetricSpace Y] [CompleteSpace Y] {S D : Set Y}

private lemma converges_iff {l : Filter Y} [l.NeBot]
    (hs : IsClosed S) (hd : D ⊆ S) (hc : S ⊆ closure D) :
    (∃ y ∈ S, l ≤ 𝓝 y) ↔ ∀ r : ℚ, (0 : ℝ) < r → ∃ d : D, closedBall (d : Y) r ∈ l := by
  constructor
  · rintro ⟨y, hy, hl⟩ r hr
    obtain ⟨d, hd, h⟩ := mem_closure_iff.mp (hc hy) _ hr
    exact ⟨⟨d, hd⟩, hl (closedBall_mem_nhds_of_mem h)⟩
  · intro h
    have hl : Cauchy l := by
      refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
      obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (half_pos hε)
      obtain ⟨d, hd⟩ := h r hr
      exact ⟨_, hd, fun y hy z hz =>
        (dist_triangle_right y z d).trans_lt
          ((add_lt_add (hy.trans_lt hr') (hz.trans_lt hr')).trans_eq (add_halves ε))⟩
    obtain ⟨y, hy⟩ := cauchy_iff_exists_le_nhds.mp hl
    refine ⟨y, hs.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_), hy⟩
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hε
    obtain ⟨d, hmem⟩ := h r hr
    exact ⟨d, hd d.2, (mem_closedBall.mp
      (isClosed_closedBall.mem_of_tendsto (tendsto_id'.mpr hy) hmem)).trans_lt hr'⟩

private lemma measurableSet_converges [SeparableSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {f : X → ℝ → Y} (hT : Measurable T)
    (hm : ∀ t, Measurable (f · t)) (hc : ∀ x, ∀ᶠ t in endFilter (T x), ContinuousAt (f x) t)
    (hs : IsClosed S) :
    MeasurableSet {x | ∃ y ∈ S, Tendsto (f x) (endFilter (T x)) (𝓝 y)} := by
  obtain ⟨D, hd, hdct, hden⟩ :=
    (IsSeparable.of_separableSpace S).exists_countable_dense_subset
  have := hdct.to_subtype
  simp only [Tendsto, converges_iff hs hd hden]
  rw [ofPred_forall]
  refine .iInter fun r => .imp (.const _) ?_
  rw [ofPred_exists]
  exact .iUnion fun d => measurableSet_eventually_end hT hm hc isClosed_closedBall

private lemma measurableSet_diverges {f : X → ℝ → ℝ} (hT : Measurable T)
    (hm : ∀ t, Measurable (f · t)) (hc : ∀ x, ∀ᶠ t in endFilter (T x), ContinuousAt (f x) t) :
    MeasurableSet {x | Tendsto (f x) (endFilter (T x)) atTop} := by
  have h : MeasurableSet {x | ∀ n : ℕ, ∀ᶠ t in endFilter (T x), n ≤ f x t} := by
    rw [ofPred_forall]
    exact .iInter fun _ => measurableSet_eventually_end hT hm hc isClosed_Ici
  apply h.congr
  ext x
  simp only [mem_ofPred, Filter.tendsto_atTop]
  refine ⟨fun h r => ?_, fun h n => h n⟩
  obtain ⟨n, hn⟩ := exists_nat_ge r
  exact (h n).mono fun _ ht => hn.trans ht

end

lemma end_cont (z : Phase ι d) :
    ∀ᶠ t in (m.vf d).endFilter s z, t ≠ 0 ∧
      ContinuousAt (fun u => ((m.vf d).flow (s.time u) z).1) t := by
  by_cases hz : z ∈ (m.vf d).dom
  · exact ((m.vf d).eventually_time_mem_times s hz).mono fun t ht =>
      ⟨ht.1.ne', (((m.vf d).hasDerivAt_flow ht.2).continuousAt.comp
        s.continuous_time.continuousAt).fst⟩
  · have hx (t) : (m.vf d).flow t z = z :=
      (m.vf d).flow_of_notMem (fun h => hz ((m.vf d).mem_dom h))
    rw [VF.endFilter, (m.vf d).life_eq_zero_iff.mpr hz, endFilter_of_ne_top ENNReal.zero_ne_top,
      ENNReal.toReal_zero]
    simp_rw [hx]
    exact (eventually_mem_nhdsWithin).mono fun _ ht => ⟨ne_of_lt ht, continuousAt_const⟩

private lemma meas_life : MeasurableSet {z : Phase ι d | (m.vf d).life s z = ⊤} :=
  measurableSet_eq_fun ((m.vf d).measurable_life s) measurable_const

private lemma meas_infinite (p : Phase ι d → Filter ℝ → Prop)
    (h : MeasurableSet {z | p z ((m.vf d).endFilter s z)}) :
    MeasurableSet {z | z ∈ ordinary ∧ (m.vf d).life s z = ⊤ ∧ p z atTop} := by
  refine (isOpen_ordinary.measurableSet.inter ((m.meas_life s).inter h)).congr ?_
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred]
  exact and_congr_right fun _ => and_congr_right fun hz => by
    rw [VF.endFilter, hz, endFilter_top]

lemma measurableSet_normal : MeasurableSet {z : Phase ι d | m.Normal s z} := by
  let f (z : Phase ι d) (t : ℝ) := t⁻¹ • ((m.vf d).flow (s.time t) z).1
  apply m.meas_infinite s (fun z l => ∃ v, Tendsto (f z) l (𝓝 v))
  have hm (t) : Measurable (f · t) :=
    ((m.vf d).measurable_flow_const (s.time t)).fst.const_smul t⁻¹
  have hc (z) : ∀ᶠ t in (m.vf d).endFilter s z, ContinuousAt (f z) t :=
    (m.end_cont s z).mono fun _ ht => (continuousAt_id.inv₀ ht.1).smul ht.2
  simpa only [Set.mem_univ, true_and] using
    measurableSet_converges ((m.vf d).measurable_life s) hm hc isClosed_univ

lemma measurableSet_super : MeasurableSet {z : Phase ι d | m.Super s z} := by
  apply m.meas_infinite s (fun z l =>
    Tendsto (fun t => diameter ((m.vf d).flow (s.time t) z).1 / t) l atTop)
  apply measurableSet_diverges ((m.vf d).measurable_life s)
  · exact fun t => (continuous_diameter.measurable.comp
      ((m.vf d).measurable_flow_const (s.time t)).fst).div_const t
  · exact fun z => (m.end_cont s z).mono fun _ ht =>
      (continuous_diameter.continuousAt.comp ht.2).div continuousAt_id ht.1

lemma measurableSet_explosive : MeasurableSet {z : Phase ι d | m.Explosive s z} := by
  unfold Explosive
  rw [Set.ofPred_and, Set.ofPred_and]
  refine isOpen_ordinary.measurableSet.inter ((m.meas_life s).compl.inter ?_)
  apply measurableSet_diverges ((m.vf d).measurable_life s)
  · exact fun t => continuous_diameter.measurable.comp
      ((m.vf d).measurable_flow_const (s.time t)).fst
  · exact fun z => (m.end_cont s z).mono fun _ ht => continuous_diameter.continuousAt.comp ht.2

lemma measurableSet_collision : MeasurableSet {z : Phase ι d | m.Collision s z} := by
  unfold Collision
  rw [Set.ofPred_and, Set.ofPred_and]
  refine isOpen_ordinary.measurableSet.inter ((m.meas_life s).compl.inter ?_)
  exact measurableSet_converges ((m.vf d).measurable_life s)
    (fun t => ((m.vf d).measurable_flow_const (s.time t)).fst)
    (fun z => (m.end_cont s z).mono fun _ ht => ht.2) isOpen_regularConfig.isClosed_compl

end OAI.MathematicalPhysics.NewtonianGravity.Mass
