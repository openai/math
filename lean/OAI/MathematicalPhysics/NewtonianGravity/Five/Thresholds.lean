module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Setup
public import OAI.MathematicalPhysics.NewtonianGravity.One.Specs
import OAI.MathematicalPhysics.NewtonianGravity.LevelBasic
import Mathlib.MeasureTheory.Integral.Indicator
import OAI.MathematicalPhysics.NewtonianGravity.Extra
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Pos.Lifetime
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Threshold proofs (Paper V)

* Tightness facts (Portmanteau and compactness).
  `AtomBound.eventually`, `AtomBound.not_tight`.
* `System.infinity_classical_explosion`: for the general system of
  Theorem 1.1, equality of the three masses at infinity to explosion
  probability.
* Application to Newtonian systems as in §11. We use Paper I via the
  interface proposition `One.Thresholds`; in particular its exclusions
  already cover collision-nullity at the levels in question. For continuity
  and strict increase we use atomlessness of finite lifetimes and the
  positivity assertion on intervals; for the bound by one it suffices to
  apply strict increase at a larger time.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Five

open Filter Topology Set MeasureTheory
open scoped NNReal OnePoint
open scoped FastNormed

section Tightness

variable {X α : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [CompactSpace X] [SecondCountableTopology X]
  {ν : α → ProbabilityMeasure X} {l : Filter α} {x : X} {U : Set X} {a r : ℝ≥0}

omit [SecondCountableTopology X] in
private lemma near_clusters : map ν l ≤ 𝓝ˢ {Λ | MapClusterPt Λ l ν} :=
  isCompact_univ.le_nhdsSet_of_clusterPt univ_mem fun _ _ h => h

omit [TopologicalSpace X] [BorelSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] in
private lemma atom_lt {Λ : ProbabilityMeasure X} :
    a < Λ U ↔ (a : ENNReal) < Λ.toMeasure U := by
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_lt_coe]

public lemma AtomBound.eventually (h : AtomBound ν l x r) (ha : a < r) (hU : U ∈ 𝓝 x) :
    ∀ᶠ i in l, a < ν i U := by
  change {Λ | a < Λ U} ∈ map ν l
  refine near_clusters (mem_nhdsSet_iff_forall.mpr fun Λ hΛ => ?_)
  have hm := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (tendsto_id (x := 𝓝 Λ))
    (isOpen_interior (s := U))
  have hx : a < Λ (interior U) :=
    (ha.trans_le (h Λ hΛ)).trans_le
      (Λ.apply_mono (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hU)))
  exact (eventually_lt_of_lt_liminf ((atom_lt.mp hx).trans_le hm)).mono fun _ h' =>
    (atom_lt.mpr h').trans_le (ProbabilityMeasure.apply_mono _ interior_subset)

public lemma AtomBound.not_tight [l.NeBot] (h : AtomBound ν l x r) (hr : 0 < r) (hx : x ∉ U) :
    ¬ TightOn ν l U := by
  intro h'
  obtain ⟨a, ha, har⟩ := exists_between hr
  obtain ⟨C, hC, hc, hm⟩ := h' a ha
  obtain ⟨_, hi, hi'⟩ := (hm.and (h.eventually har
    (hc.isClosed.isOpen_compl.mem_nhds (mt (@hC x) hx)))).exists
  exact lt_asymm hi hi'

private lemma tight_of_clusters (hU : IsOpen U)
    (h : ∀ Λ, MapClusterPt Λ l ν → Λ.toMeasure Uᶜ = 0) : TightOn ν l U := by
  intro ε hε
  -- Neighborhoods of the excluded set (we'll use one uniformly).
  let J := {s : Set X // IsOpen s ∧ Uᶜ ⊆ s}
  have : Nonempty J := ⟨⟨univ, isOpen_univ, subset_univ _⟩⟩
  let A (j : J) := {Λ : ProbabilityMeasure X | Λ.toMeasure (closure j.1) < ε}
  have hopen (j) : IsOpen (A j) :=
    isOpen_iff_mem_nhds.mpr fun _ hΛ =>
      eventually_lt_of_limsup_lt ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
        tendsto_id isClosed_closure).trans_lt hΛ)
  have hc : IsCompact {Λ | MapClusterPt Λ l ν} := isClosed_setOfPred_clusterPt.isCompact
  have cov : {Λ | MapClusterPt Λ l ν} ⊆ ⋃ j, A j := by
    intro Λ hΛ
    obtain ⟨t, hst, ht, hm⟩ := Uᶜ.exists_isOpen_lt_of_lt _
      ((h Λ hΛ).trans_lt (ENNReal.coe_pos.mpr hε))
    obtain ⟨s, hs, hs', hs'', _⟩ :=
      exists_open_between_and_isCompact_closure hU.isClosed_compl.isCompact ht hst
    exact mem_iUnion.mpr ⟨⟨s, hs, hs'⟩, (measure_mono hs'').trans_lt hm⟩
  have mono {i j : J} (h : i.1 ⊆ j.1) : A j ⊆ A i :=
    fun _ hm => (measure_mono (closure_mono h)).trans_lt hm
  obtain ⟨j, hj⟩ := hc.elim_directed_cover A hopen cov fun i j =>
    ⟨⟨_, i.2.1.inter j.2.1, subset_inter i.2.2 j.2.2⟩,
      mono inter_subset_left, mono inter_subset_right⟩
  refine ⟨j.1ᶜ, compl_subset_comm.mp j.2.2, j.2.1.isClosed_compl.isCompact, ?_⟩
  have he : ∀ᶠ i in l, ν i ∈ A j :=
    near_clusters (mem_nhdsSet_iff_forall.mpr fun _ hΛ => (hopen j).mem_nhds (hj hΛ))
  filter_upwards [he] with i hi
  rw [compl_compl, ← ENNReal.coe_lt_coe,
    ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact (measure_mono subset_closure).trans_lt hi

end Tightness

namespace Readings

variable {α E : Type} [TopologicalSpace E] [T2Space E] [WeaklyLocallyCompactSpace E]
  [SecondCountableTopology E] {ν : Readings α E} {l : Filter α}
  {P : ProbabilityMeasure (K E) → Prop}

-- A criterion for tightness / lower bounds:
-- simultaneous convergence with a good limit under any ultrafilter.
private def HasLimits (ν : Readings α E) (l : Filter α)
    (P : ProbabilityMeasure (K E) → Prop) : Prop :=
  ∀ u : Ultrafilter α, ↑u ≤ l → ∃ Λ, ν.Converges u Λ ∧ P Λ

private lemma Converges.hasLimits {Λ} (h : ν.Converges l Λ) (hΛ : P Λ) : ν.HasLimits l P :=
  fun _ hu => ⟨Λ, ⟨h.1.mono_left hu, h.2.1.mono_left hu, h.2.2.mono_left hu⟩, hΛ⟩

private lemma HasLimits.cluster (h : ν.HasLimits l P)
    {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {f : α → Y} {Q : Y → Prop} (π : ProbabilityMeasure (K E) → Y)
    (hf : ∀ l' Λ, ν.Converges l' Λ → Tendsto f l' (𝓝 (π Λ)))
    (hQ : ∀ Λ, P Λ → Q (π Λ)) :
    ∀ y, MapClusterPt y l f → Q y := by
  intro y hy
  obtain ⟨u, hu, ht⟩ := mapClusterPt_iff_ultrafilter.mp hy
  obtain ⟨Λ, hconv, hP⟩ := h u hu
  rw [tendsto_nhds_unique ht (hf _ _ hconv)]
  exact hQ _ hP

private lemma HasLimits.lower {r} (h : ν.HasLimits l fun Λ => r ≤ Λ {K.star}) :
    ν.Lower l r := by
  have h1 (Λ : ProbabilityMeasure (K E)) (hΛ : r ≤ Λ {K.star}) : r ≤ K.fstLaw Λ {∞} := by
    rw [K.fstLaw, ProbabilityMeasure.map_apply _ measurable_fst.aemeasurable (measurableSet_singleton _)]
    exact hΛ.trans (Λ.apply_mono (singleton_subset_iff.mpr rfl))
  have h2 (Λ : ProbabilityMeasure (K E)) (hΛ : r ≤ Λ {K.star}) : r ≤ K.sndLaw Λ {∞} := by
    rw [K.sndLaw, ProbabilityMeasure.map_apply _ measurable_snd.aemeasurable (measurableSet_singleton _)]
    exact hΛ.trans (Λ.apply_mono (singleton_subset_iff.mpr rfl))
  exact ⟨h.cluster id (fun _ _ h => h.1) (fun _ => id),
    h.cluster K.fstLaw (fun _ _ h => h.2.1) h1,
    h.cluster K.sndLaw (fun _ _ h => h.2.2) h2,
    h.cluster K.fstLaw (fun _ _ h => (K.continuous_fstLaw.tendsto _).comp h.1) h1,
    h.cluster K.sndLaw (fun _ _ h => (K.continuous_sndLaw.tendsto _).comp h.1) h2⟩

private lemma HasLimits.tight {U} (hU : IsOpen U)
    (h : ν.HasLimits l fun Λ => Λ.toMeasure (K.emb '' U)ᶜ = 0) : ν.Tight l U := by
  have ho : IsOpen ({∞}ᶜ : Set (OnePoint E)) := isClosed_singleton.isOpen_compl
  refine ⟨tight_of_clusters (K.isOpenEmbedding_emb.isOpenMap _ hU)
      (h.cluster id (fun _ _ h => h.1) (fun _ => id)),
    tight_of_clusters ho (h.cluster K.fstLaw (fun _ _ h => h.2.1) ?_),
    tight_of_clusters ho (h.cluster K.sndLaw (fun _ _ h => h.2.2) ?_)⟩
  · intro Λ hΛ
    rw [compl_compl, K.fstLaw, ProbabilityMeasure.map_apply' _ measurable_fst.aemeasurable
      (measurableSet_singleton _)]
    refine measure_mono_null ?_ hΛ
    rintro _ hz ⟨w, _, rfl⟩
    exact OnePoint.coe_ne_infty w.1 hz
  · intro Λ hΛ
    rw [compl_compl, K.sndLaw, ProbabilityMeasure.map_apply' _ measurable_snd.aemeasurable
      (measurableSet_singleton _)]
    refine measure_mono_null ?_ hΛ
    rintro _ hz ⟨w, _, rfl⟩
    exact OnePoint.coe_ne_infty w.2 hz

private lemma Converges.tight {Λ} (h : ν.Converges l Λ) (hm : K.InfinityMass Λ 0) :
    ν.Tight l univ := by
  refine HasLimits.tight isOpen_univ (h.hasLimits ?_)
  obtain ⟨_, h1, h2⟩ := hm
  rw [K.fstLaw, ProbabilityMeasure.map_apply _ measurable_fst.aemeasurable (measurableSet_singleton _),
    ProbabilityMeasure.null_iff_toMeasure_null] at h1
  rw [K.sndLaw, ProbabilityMeasure.map_apply _ measurable_snd.aemeasurable (measurableSet_singleton _),
    ProbabilityMeasure.null_iff_toMeasure_null] at h2
  refine measure_mono_null ?_ (measure_union_null h1 h2)
  rintro ⟨x, y⟩ h
  cases x with
  | infty => exact .inl rfl
  | coe x =>
    cases y with
    | infty => exact .inr rfl
    | coe y => exact (h ⟨(x, y), mem_univ _, rfl⟩).elim

end Readings

namespace System

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (S : System E) (μ : ProbabilityMeasure (E × E))

/-- All three masses at infinity in the propagation theorem equal the
probability of not surviving. -/
public lemma infinity_classical (t : ℝ) :
    K.InfinityMass (S.classical t μ) (μ (S.vf.source t)ᶜ) := by
  have h (s : Set (K E)) (hs : MeasurableSet s) (hin : K.star ∈ s)
      (hout : ∀ z, K.emb z ∉ s) : S.classical t μ s = μ (S.vf.source t)ᶜ := by
    rw [S.classical_apply t μ hs]
    congr 1
    ext z
    change S.F t z ∈ s ↔ t ∉ S.vf.times z
    by_cases hz : t ∈ S.vf.times z
    · rw [S.F_of_mem hz]
      exact iff_of_false (hout _) (not_not.mpr hz)
    · rw [S.F_of_notMem hz]
      exact iff_of_true hin hz
  refine ⟨h _ (measurableSet_singleton _) rfl K.emb_ne_star, ?_, ?_⟩
  · rw [K.fstLaw, ProbabilityMeasure.map_apply _ measurable_fst.aemeasurable (measurableSet_singleton _)]
    exact h _ ((measurableSet_singleton _).preimage measurable_fst) rfl
      (fun z => OnePoint.coe_ne_infty z.1)
  · rw [K.sndLaw, ProbabilityMeasure.map_apply _ measurable_snd.aemeasurable (measurableSet_singleton _)]
    exact h _ ((measurableSet_singleton _).preimage measurable_snd) rfl
      (fun z => OnePoint.coe_ne_infty z.2)

/-- Under the goodness hypothesis, equivalently: the masses at infinity
equal the probability of explosion by the observation time. -/
public lemma infinity_classical_explosion (s) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ᵐ z ∂μ.toMeasure, z ∈ S.good (s.time t)) :
    K.InfinityMass (S.classical (s.time t) μ)
      (μ {z | z ∈ S.explosion s ∧ S.vf.life s z ≤ ENNReal.ofReal t}) := by
  rw [S.good_time s ht] at h
  suffices μ {z | z ∈ S.explosion s ∧ S.vf.life s z ≤ ENNReal.ofReal t} =
      μ (S.vf.source (s.time t))ᶜ from this.symm ▸ S.infinity_classical μ _
  apply congrArg ENNReal.toNNReal
  apply measure_congr
  filter_upwards [h] with z hz
  apply propext
  change _ ∧ _ ↔ s.time t ∉ S.vf.times z
  rw [← not_lt, ← S.vf.time_mem_times s ht]
  exact ⟨And.right, fun h => ⟨hz.resolve_left h, h⟩⟩

end System

namespace Gravity

variable {n d : ℕ} {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {P : Gravity (Fin n) d E} {m : Mass (Fin n)} {l : Level d}
  {μ : ProbabilityMeasure (Phase (Fin n) d)} {ψ : ℝ → State E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
public lemma admissible_of_not_exception (hr : P.Reference m) (hd : d = 2 ∨ d = 3)
    (hac : (μ : Measure _) ≪ m.vol l)
    (h : ¬(n = 2 ∧ d = 2 ∧ ∃ e, l = .joint e 0)) :
    m.Admissible l := by
  have hl : ∀ᵐ z ∂μ.toMeasure, z ∈ m.locus l := hac.ae_le (m.ae_mem_locus l)
  have he := hr.positive.admissible_or_exception P.count hd hl.exists
  rw [Fintype.card_fin] at he
  exact he.resolve_right h

namespace Setup

/-! ## Finite propagation at any level -/

private lemma measurable_observe (t : ℝ) : Measurable (P.observe m t) :=
  Measurable.ite ((m.vf d).isOpen_source _).measurableSet
    (K.continuous_emb.measurable.comp (P.embedPhase.continuous.measurable.comp
      ((m.vf d).measurable_flow.comp (measurable_const.prodMk measurable_id))))
    measurable_const

variable (hs : P.Setup m l μ ψ) (I : One.ThresholdsAt m l)
include hs

private lemma initial {α : Type} {f : Filter α} {h : α → ℝ} (hh : Tendsto h f (𝓝[>] 0)) :
    Initial f h (ψ ∘ h) (P.embedLaw μ) :=
  ⟨hh, hs.launch.comp hh⟩

private lemma compatible :
    ∀ᵐ z ∂μ.toMeasure, P.Compatible z ∧ z ∈ ordinary := by
  apply hs.ac.ae_le
  filter_upwards [m.ae_mem_locus l] with z hz
  refine ⟨hs.reference.compatible (fun h => m.com_of_mem_locus l hz ?_), hz.2⟩
  rw [hs.lab, h]; rfl

private lemma path :
    ∀ᵐ z ∂μ.toMeasure, ∀ t, P.system.F t (P.embedPhase z) = P.observe m t z := by
  filter_upwards [hs.compatible] with z hz t
  obtain ⟨ht, hf⟩ := hs.reference.flow_bridge hz.1 t
  classical
  exact if_congr ht (congrArg K.emb hf) rfl

private lemma law (t : ℝ) :
    (P.limitLaw μ t : Measure _) = Measure.map (P.observe m t) μ := by
  rw [limitLaw, System.classical_def, ProbabilityMeasure.toMeasure_map,
    embedLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (P.system.measurable_F _) P.embedPhase.continuous.measurable]
  apply Measure.map_congr
  exact hs.path.mono fun _ h => h t

section

include I

private lemma regular (s : Side) :
    ∀ᵐ z ∂(P.embedLaw μ).toMeasure, z ∈ P.system.omega \ P.system.collision s := by
  rw [embedLaw, ProbabilityMeasure.toMeasure_map]
  refine (ae_map_iff P.embedPhase.continuous.measurable.aemeasurable
    (P.system.isOpen_omega.measurableSet.diff (P.system.measurableSet_collision s))).mpr ?_
  filter_upwards [hs.compatible, I.ae_classified.filter_mono hs.ac.ae_le] with z hz hc
  refine ⟨(P.omega_embed z).mpr hz.2, fun hcol => ?_⟩
  have he : m.Explosive s z := by
    have hf := mt (hs.reference.life_top hz.1 s).mp hcol.2.1
    rcases hc s with h | h | h
    · exact (hf h.2.1).elim
    · exact (hf h.2.1).elim
    · exact h
  exact disjoint_left.mp (P.system.disjoint_collision_explosion s) hcol
    ((hs.reference.explosion_bridge hz.1 s).mpr he)

private lemma good :
    ∀ᵐ z ∂(P.embedLaw μ).toMeasure, ∀ t, z ∈ P.system.good t := by
  filter_upwards [hs.regular I .past, hs.regular I .future] with z hp hf t
  rcases le_total 0 t with ht | ht
  · exact P.system.good_of_notMem_collision .future z hf t ht
  · simpa only [Side.time_past, neg_neg] using
      P.system.good_of_notMem_collision .past z hp (-t) (neg_nonneg.mpr ht)

private lemma finiteConclusion (F : P.system.FiniteTheory) : P.FiniteConclusion m μ ψ where
  good := hs.good I
  path := hs.path
  measurable_observe := measurable_observe
  law := hs.law
  recovery := hs.compatible.mono fun _ hz t _ => hs.reference.compatible_flow hz.1 t
  tendsto hh ht := F.tendsto (hs.initial hh) ((hs.good I).mono fun _ hz => hz _) ht

end

/-! ## Fixed-time threshold -/

private lemma finite_mass (s : Side) {t} (ht : 0 ≤ t) :
    K.InfinityMass (P.limitLaw μ (s.time t)) (P.defect m μ s t) := by
  suffices P.defect m μ s t = (P.embedLaw μ) (P.system.vf.source (s.time t))ᶜ by
    rw [this]
    exact P.system.infinity_classical _ _
  rw [defect, embedLaw, ProbabilityMeasure.map_apply _ P.embedPhase.continuous.measurable.aemeasurable
    (P.system.vf.isOpen_source _).measurableSet.compl]
  apply congrArg ENNReal.toNNReal
  apply measure_congr
  filter_upwards [hs.compatible] with z hz
  apply propext
  change _ ≤ _ ↔ s.time t ∉ P.system.vf.times (P.embedPhase z)
  rw [(hs.reference.flow_bridge hz.1 _).1, ← s.time_mul,
    (m.vf d).time_mem_times s (mul_nonneg P.speed_pos.le ht), not_lt]

private lemma fixed_lower (F : P.FiniteConclusion m μ ψ) (s : Side) {t} (ht : 0 ≤ t) :
    (P.readings ψ id (fun _ => s.time t)).Lower (𝓝[>] 0) (P.defect m μ s t) :=
  Readings.HasLimits.lower <| Readings.Converges.hasLimits
    (F.tendsto tendsto_id tendsto_const_nhds) (hs.finite_mass s ht).1.ge

private lemma defect_zero (s) : P.defect m μ s 0 = 0 := by
  rw [defect, mul_zero, ENNReal.ofReal_zero, ProbabilityMeasure.null_iff_toMeasure_null]
  exact measure_eq_zero_iff_ae_notMem.mpr (hs.compatible.mono fun _ hz =>
    ((m.vf d).life_pos s hz.2).not_ge)

private lemma continuous_defect (s) : Continuous (P.defect m μ s) := by
  have := Fintype.one_lt_card_iff_nontrivial.mp P.count
  let f (t : ℝ) := ENNReal.ofReal (P.speed * t)
  have hf : Continuous f := ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
  let D (t) := {z | (m.vf d).life s z ≤ f t}
  have hD (t) : MeasurableSet (D t) := measurableSet_le ((m.vf d).measurable_life s) measurable_const
  refine continuous_iff_continuousAt.mpr fun t => ?_
  change Tendsto (fun u => μ (D u)) (𝓝 t) (𝓝 (μ (D t)))
  apply ENNReal.tendsto_coe.mp
  simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ (hD t) hD ?_
  apply hs.ac.ae_le
  filter_upwards [hs.reference.positive.ae_life_ne l s (a := f t) ENNReal.ofReal_ne_top] with z hz
  rcases hz.lt_or_gt with h | h
  · exact ((hf.tendsto t).eventually (lt_mem_nhds h)).mono fun _ h' => iff_of_true h'.le h.le
  · exact ((hf.tendsto t).eventually (gt_mem_nhds h)).mono fun _ h' => iff_of_false h'.not_ge h.not_ge

section

include I

omit hs [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma strict (P : Gravity (Fin n) d E) (s) (h : 6 ≤ n) (hac : m.vol l ≪ μ) :
    StrictMonoOn (P.defect m μ s) (Ici 0) ∧ ∀ t, P.defect m μ s t < 1 := by
  let D (t) := {z | (m.vf d).life s z ≤ ENNReal.ofReal (P.speed * t)}
  have mono : Monotone D := fun _ _ h _ hz =>
    le_trans hz (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h P.speed_pos.le))
  suffices hstrict : StrictMonoOn (fun t => μ (D t)) (Ici 0) by
    refine ⟨hstrict, fun t => ?_⟩
    obtain ⟨u, hu⟩ := exists_gt (max 0 t)
    have hm := le_max_left 0 t
    exact lt_of_lt_of_le ((μ.apply_mono (mono (le_max_right 0 t))).trans_lt
      (hstrict hm (hm.trans hu.le) hu)) (μ.apply_le_one _)
  intro a ha b _ hab
  have ha' := mul_nonneg P.speed_pos.le ha
  have hab' := mul_lt_mul_of_pos_left hab P.speed_pos
  have hD : MeasurableSet (D a) := measurableSet_le ((m.vf d).measurable_life s) measurable_const
  change μ (D a) < μ (D b)
  rw [← ENNReal.coe_lt_coe, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ← tsub_pos_iff_lt,
    ← measure_sdiff (mono hab.le) hD.nullMeasurableSet (measure_ne_top _ _)]
  refine pos_iff_ne_zero.mpr fun he => ?_
  refine (I.pos_explosive h s _ _ ha' hab').ne' (measure_mono_null ?_ (hac he))
  rintro z ⟨hz, hl, hu⟩
  change (m.vf d).life s z ≤ _ ∧ ¬ (m.vf d).life s z ≤ _
  rw [← ENNReal.ofReal_toReal hz.2.1]
  exact ⟨ENNReal.ofReal_le_ofReal hu.le,
    ((ENNReal.ofReal_lt_ofReal_iff (ha'.trans_lt hl)).mpr hl).not_ge⟩

private lemma defect_small (s) (h : n ≤ 5) (t) : P.defect m μ s t = 0 := by
  rw [defect, ProbabilityMeasure.null_iff_toMeasure_null, measure_eq_zero_iff_ae_notMem]
  exact hs.ac.ae_le <| (I.ae_complete h).mono fun _ hz he =>
    ENNReal.ofReal_ne_top (top_unique ((hz s).ge.trans he))

private lemma carried (h : n ≤ 5) (t) :
    (P.limitLaw μ t).toMeasure (K.emb '' P.system.omega)ᶜ = 0 := by
  have hm := (K.isOpenEmbedding_emb.isOpenMap _ P.system.isOpen_omega).measurableSet.compl
  rw [limitLaw, System.classical_apply' _ _ _ hm, embedLaw,
    ProbabilityMeasure.map_apply' _ P.embedPhase.continuous.measurable.aemeasurable
      (hm.preimage (P.system.measurable_F t)),
    measure_eq_zero_iff_ae_notMem]
  filter_upwards [hs.compatible, (I.ae_complete h).filter_mono hs.ac.ae_le] with z hz hc
  have hall (s) := P.system.complete s ((hs.reference.life_top hz.1 s).mp (hc s))
  have ht : t ∈ P.system.vf.times (P.embedPhase z) := by
    rcases le_total 0 t with ht | ht
    · exact hall .future t ht
    · simpa only [Side.time_past, neg_neg] using hall .past (-t) (neg_nonneg.mpr ht)
  exact fun he => he ⟨_, P.system.vf.flow_mem ht, (P.system.F_of_mem ht).symm⟩

private lemma tight (F : P.FiniteConclusion m μ ψ) (h : n ≤ 5) (J : Set ℝ) (hc : IsCompact J) :
    (P.readings ψ Prod.fst Prod.snd).Tight (𝓝[>] 0 ×ˢ 𝓟 J) P.system.omega := by
  -- Under any ultrafilter the times converge; apply finite propagation.
  apply Readings.HasLimits.tight P.system.isOpen_omega
  intro u hu
  obtain ⟨t, _, ht⟩ := hc.ultrafilter_le_nhds (u.map Prod.snd) (tendsto_snd.mono_left hu)
  exact ⟨_, F.tendsto (tendsto_fst.mono_left hu) ht, hs.carried I h t⟩

end

/-! ## Threshold at diverging times -/

omit hs in
private lemma escape_eq_union (s) :
    escapeMass m μ s = μ ({z | m.Explosive s z} ∪ {z | m.Super s z}) := by
  apply ENNReal.coe_injective
  rw [escapeMass, ENNReal.coe_add]
  simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact (measure_union (disjoint_left.mpr fun _ he hs => he.2.1 hs.2.1)
    (m.measurableSet_super s)).symm

public lemma escape (s) :
    (P.embedLaw μ) (P.system.escape s) = escapeMass m μ s := by
  rw [embedLaw, ProbabilityMeasure.map_apply _ P.embedPhase.continuous.measurable.aemeasurable
    (P.system.measurableSet_escape s),
    escape_eq_union]
  apply congrArg ENNReal.toNNReal
  apply measure_congr
  filter_upwards [hs.compatible] with z hz
  exact propext (or_congr (hs.reference.explosion_bridge hz.1 s) (hs.reference.super_bridge hz.1 s))

include I

private lemma escape_zero (s) (h : n ≤ 4) : escapeMass m μ s = 0 := by
  rw [escape_eq_union, ProbabilityMeasure.null_iff_toMeasure_null,
    measure_eq_zero_iff_ae_notMem]
  apply hs.ac.ae_le
  filter_upwards [I.ae_normal h] with z hz
  exact fun he => (hz s).not_anomalous he.symm

omit hs in
private lemma escape_pos (s) (h : 5 ≤ n) (hac : m.vol l ≪ μ) : 0 < escapeMass m μ s := by
  rw [escape_eq_union, pos_iff_ne_zero, Ne, ProbabilityMeasure.null_iff_toMeasure_null]
  intro he
  exact (I.pos_super h).ne' (measure_mono_null (fun _ hz => .inr (hz s)) (hac he))

omit I in
private lemma scaled_lower (L : P.system.LongTheory) (s) {τ} (ht : Tendsto τ (𝓝[>] 0) atTop) :
    (P.scaledReadings ψ s τ).Lower (𝓝[>] 0) (escapeMass m μ s) := by
  apply Readings.HasLimits.lower
  intro u hu
  obtain ⟨Λ, hlim⟩ : ∃ Λ, Tendsto (P.scaledReadings ψ s τ).joint u (𝓝 Λ) :=
    ⟨_, (u.map (P.scaledReadings ψ s τ).joint).le_nhds_lim⟩
  have hh := tendsto_id.mono_left hu
  have ht' := ht.mono_left hu
  refine ⟨Λ, ⟨hlim, L.marginals hh ψ s ht' hlim⟩, ?_⟩
  rw [← hs.escape s]
  exact (L.lower (hs.initial hh) s ht' hlim.mapClusterPt).2

/-! ## Assembly -/

private theorem results (F : P.system.FiniteTheory) (L : P.system.LongTheory) :
    P.Results m l μ ψ := by
  have hf := hs.finiteConclusion I F
  refine {
    toFiniteConclusion := hf
    finite_mass := hs.finite_mass
    fixed_lower := hs.fixed_lower hf
    tight := hs.tight I hf
    defect_zero := hs.defect_zero
    defect_small := hs.defect_small I
    continuous_defect := hs.continuous_defect
    strict := strict I P
    scaled_lower := hs.scaled_lower L
    attain := ?_
    escape_zero := hs.escape_zero I
    escape_pos := escape_pos I
  }
  intro s
  have ho : P.system.Ordered := by
    refine ⟨1, ⟨zero_lt_one, one_lt_two⟩, fun i => ?_⟩
    rw [show (P.system.pair i).alpha = 1 from rfl, sub_self, mul_zero]
  obtain ⟨τ, Λ, ht, hj, _, hp, hjm, hm⟩ := L.attain (hs.initial tendsto_id) s (hs.regular I s)
  have hlim : (P.scaledReadings ψ s τ).Converges (𝓝[>] 0) Λ :=
    ⟨hj, L.marginals tendsto_id ψ s ht hj⟩
  have hmass : K.InfinityMass Λ (escapeMass m μ s) := by
    rw [← hs.escape s]
    exact ⟨hjm, hp, hm ho⟩
  exact ⟨τ, Λ, ht, hlim, hmass, fun he => hlim.tight (he ▸ hmass)⟩

end Setup

/-- Thresholds from Paper I and the two propagation theorems. -/
public theorem thresholds (I : One.Thresholds)
    (main : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (S : System E), S.FiniteTheory ∧ S.LongTheory) : Thresholds := by
  intro n d E _ _ _ _ _ P m l μ ψ hs
  have hn : 2 ≤ n := by simpa only [Fintype.card_fin] using P.count
  have hI := I hn hs.dim hs.reference.positive hs.reference.total hs.admissible
  obtain ⟨F, L⟩ := main P.system
  exact hs.results hI F L

end Gravity
end OAI.MathematicalPhysics.NewtonianGravity.Five
