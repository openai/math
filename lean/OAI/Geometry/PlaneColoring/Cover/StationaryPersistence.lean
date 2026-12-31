module

public import OAI.Geometry.PlaneColoring.Cover.GenericStationaryLaw
public import OAI.Geometry.PlaneColoring.Cover.AnalyticSelection
public import OAI.Geometry.PlaneColoring.Cover.Patch.SparseGluing
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.UniformOn

/-!
# Persistence for the generic stationary law

Modify a sample on a random coset of a sparse sublattice, preserving
stationarity. If modifications tend to the identity, then for any listed
closed event having occurred, it must hold for the modified covers
frequently (a.s.): closedness gives a one-sided indicator limit inequality,
while the law-continuity choice means probabilities converge. If the event
can be erased by tiny changes on a fixed ball, selection supplies
modifications contradicting this lemma.
-/

@[expose] public section

noncomputable section

open Set Filter _root_.Topology TopologicalSpace _root_.MeasureTheory
open scoped ENNReal
namespace OAI.Geometry.PlaneColoring.Cover

open Metric

variable {μ : ProbabilityMeasure Cover} {A : Set Cover}

/-- If stationary random covers converge pointwise and the limiting law was
chosen for continuity of a closed event, occurrences cannot be lost. -/
lemma random_stability {X : Type*} [MeasurableSpace X] (m : ProbabilityMeasure X)
    {g : X → Cover} (hg : MeasurePreserving g m μ)
    {f : ℕ → X → Cover} (hf : ∀ n, Measurable (f n))
    (hfs : ∀ n, Stationary ((m : Measure X).map (f n)))
    (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hA : IsClosed A) (hstable : Stable μ A) :
    ∀ᵐ x ∂(m : Measure X), g x ∈ A → ∃ᶠ n in atTop, f n x ∈ A := by
  let ν (n) := m.map (f n)
  let L (B : Set Cover) := {x | ∃ᶠ n in atTop, f n x ∈ B}
  have sub B (hB : IsClosed B) : L B ⊆ g ⁻¹' B :=
    fun x hx => hB.mem_of_frequently_of_tendsto hx (ht x)
  have hL B (hB : IsClosed B) : MeasurableSet (L B) ∧
      limsup (fun n => (ν n : Measure Cover) B) atTop ≤ (m : Measure X) (L B) := by
    let tail (n : ℕ) := ⋃ k ≥ n, f k ⁻¹' B
    have hm (n) : MeasurableSet (tail n) :=
      .iUnion fun k => .iUnion fun _ => hB.measurableSet.preimage (hf k)
    rw [show L B = ⋂ n, tail n by ext; simp [L,tail,frequently_atTop]]
    refine ⟨.iInter hm, ?_⟩
    have hanti : Antitone tail := fun i j hij =>
      iUnion_mono fun _ => iUnion_mono' fun h => ⟨le_trans hij h, Subset.rfl⟩
    rw [← (tendsto_measure_iInter_atTop (fun n => (hm n).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩).limsup_eq]
    refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
    dsimp only [ν, Function.comp_apply]
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hf n) hB.measurableSet]
    exact measure_mono (subset_iUnion₂ (s := fun k (_ : k ≥ n) => f k ⁻¹' B) n le_rfl)
  have htν : Tendsto ν atTop (𝓝 μ) := by
    refine tendsto_of_forall_isClosed_limsup_le' fun B hB => (hL B hB).2.trans ?_
    rw [← hg.measure_preimage hB.measurableSet.nullMeasurableSet]
    exact measure_mono (sub B hB)
  have hlim := (hstable ν (by simpa [ν,ProbabilityMeasure.toMeasure_map]) htν).limsup_eq
  change (g ⁻¹' A) ≤ᵐ[(m : Measure X)] L A
  rw [ae_le_set, measure_sdiff (sub _ hA) (hL A hA).1.nullMeasurableSet (measure_ne_top _ _),
      hg.measure_preimage hA.measurableSet.nullMeasurableSet, ← hlim]
  exact tsub_eq_zero_of_le (hL A hA).2

open ProbabilityTheory (uniformOn uniformOn_univ)

namespace Patch
variable {N : ℕ} [NeZero N]

private lemma mp_uniform (z : Coset N) :
    MeasurePreserving (fun c => c - z) (uniformOn univ) (uniformOn univ) := by
  have hm : Measurable (fun c => c - z) := measurable_of_countable _
  refine ⟨hm, Measure.ext_of_singleton (fun c => ?_)⟩
  rw [Measure.map_apply hm (measurableSet_singleton _),
    show (fun c => c-z) ⁻¹' {c} = {c+z} by ext; simp [sub_eq_iff_eq_add]]
  simp [uniformOn_univ]

end Patch

/-- Event determined on a set. -/
def LocalOn (A : Set Cover) (B : Set ℂ) : Prop :=
  ∀ H K : Cover, (∀ x ∈ B, ∀ a, x ∈ H a ↔ x ∈ K a) → H ∈ A → K ∈ A

open Patch

/-- An occurrence survives any measurable choice of tiny local changes
frequently (after discarding an exceptional set depending on the choices). -/
lemma stable_change {r : ℝ} (hμ : Stationary μ) (hA : IsClosed A)
    (hl : LocalOn A (closedBall 0 r)) (hs : Stable μ A)
    {f : ℕ → Cover → Cover} (hm : ∀ n, Measurable (f n))
    (hf : ∀ n, Change r (f n)) (ht : ∀ H, Tendsto (fun n => f n H) atTop (𝓝 H)) :
    ∀ᵐ H ∂(μ : Measure Cover), H ∈ A → ∃ᶠ n in atTop, f n H ∈ A := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (2 * (r + 2)) 0)
  rw [max_lt_iff] at hN
  have : NeZero N := ⟨(show 0 < N by exact_mod_cast hN.2).ne'⟩
  let m : ProbabilityMeasure (Coset N × Cover) :=
    ⟨(uniformOn univ).prod μ, by infer_instance⟩
  let F n (q : Coset N × Cover) := patch hN.1 q.1 (hf n) q.2
  have hFm (n) : Measurable (F n) :=
    measurable_from_prod_countable_right fun c => patch_measurable hN.1 c _ (hm n)
  have hFs (n) : Stationary ((m : Measure _).map (F n)) := by
    intro z
    let T (H : Cover) := H.shift (Site.vec z)
    let g := Prod.map (fun c => c - red N z) T
    have hg : MeasurePreserving g m m := (mp_uniform _).prod (hμ z)
    have he : T ∘ F n = F n ∘ g := funext fun q => (patch_shift _ _ _ _ z).symm
    have hmT := (continuous_shift (Site.vec z)).measurable
    exact ⟨hmT, by rw [Measure.map_map hmT (hFm n), he,
      ← Measure.map_map (hFm n) hg.measurable, hg.map_eq]⟩
  have h := random_stability m measurePreserving_snd hFm hFs
    (fun q => patch_tendsto _ q.1 hf ht q.2) hA hs
  have h0 := ae_iff_of_countable.mp (Measure.ae_ae_of_ae_prod h) 0 (by simp [uniformOn_univ]; finiteness)
  filter_upwards [h0] with H hh hmem
  exact (hh hmem).mono fun n => hl _ _ fun _ hx => patch_zero _ _ _ hx

lemma isClosed_inclOff {B : Set ℂ} (hB : IsClosed B) :
    IsClosed {p : Cover × Cover | ∀ x ∉ B, ∀ a, x ∈ p.1 a → x ∈ p.2 a} := by
  refine ⟨isOpen_iff_mem_nhds.mpr ?_⟩
  rintro ⟨H,K⟩ hn
  simp only [mem_compl_iff, mem_ofPred] at hn
  push Not at hn
  obtain ⟨x, hx, a, hxH, hxK⟩ := hn
  obtain ⟨D,hD,hxD,hsub⟩ := exists_compact_subset
    (hB.isOpen_compl.inter (K.closed a).isOpen_compl) ⟨hx,hxK⟩
  have hm : Disjoint (K a) D := disjoint_right.mpr fun _ hy => (hsub hy).2
  filter_upwards [((isOpen_hit a isOpen_interior).prod
    (isOpen_miss a hD)).mem_nhds (x := (H,K)) ⟨⟨x,hxH,hxD⟩,hm⟩]
  rintro _ ⟨⟨y,hyH,hy⟩,hd⟩ h
  exact disjoint_right.mp hd (interior_subset hy)
    (h y (hsub (interior_subset hy)).1 a hyH)

lemma isClosed_agreeOff {B : Set ℂ} (hB : IsClosed B) :
    IsClosed {p : Cover × Cover | AgreeOff B p.1 p.2} := by
  convert (isClosed_inclOff hB).inter ((isClosed_inclOff hB).preimage continuous_swap) using 1
  ext
  simp [AgreeOff, iff_iff_implies_and_implies, forall_and]

lemma persistence_ball {r : ℝ} (hμ : Stationary μ) (hA : IsClosed A)
    (hl : LocalOn A (closedBall 0 r)) (hs : Stable μ A) :
    ∀ᵐ H ∂(μ : Measure Cover), H ∈ A → ∀ᶠ K in 𝓝 H,
      AgreeOff (closedBall 0 r) K H → K ∈ A := by
  classical
  have : Nonempty Cover := (μ : Measure Cover).nonempty_of_neZero
  let := metrizableSpaceMetric Cover
  obtain ⟨ε, _, hε, hlim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let S n := {p : Cover × Cover |
    AgreeOff (closedBall 0 r) p.2 p.1 ∧ dist p.2 p.1 < ε n ∧ p.2 ∉ A}
  have hS (n) : MeasurableSet (S n) :=
    ((isClosed_agreeOff isClosed_closedBall).preimage continuous_swap).measurableSet.inter
      ((isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet.inter
        (measurable_snd hA.measurableSet.compl))
  choose k hkm hk using fun n => analytic_select (hS n).analyticSet (μ : Measure Cover)
  let f n H := if (H,k n H) ∈ S n then k n H else H
  have hm (n) : Measurable (f n) := Measurable.ite
    ((measurable_id.prodMk (hkm n)) (hS n)) (hkm n) measurable_id
  have hf (n) : Change r (f n) := by
    intro H
    unfold f
    split
    · exact (by assumption : (H,k n H) ∈ S n).1
    · exact fun _ _ _ => Iff.rfl
  have ht (H) : Tendsto (fun n => f n H) atTop (𝓝 H) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hlim
    unfold f
    split
    · exact (by assumption : (H,k n H) ∈ S n).2.1.le
    · simpa using (hε n).le
  filter_upwards [stable_change hμ hA hl hs hm hf ht, ae_all_iff.mpr hk] with H he hk' hH
  obtain ⟨n,hn⟩ := (he hH).exists
  filter_upwards [ball_mem_nhds H (hε n)] with K hK hag
  by_contra hnot
  have hx := hk' n ⟨K,hag,hK,hnot⟩
  rw [show f n H = k n H from ite_eq_left hx] at hn
  exact hx.2.2 hn

def IsLocal (A : Set Cover) : Prop :=
  ∃ B, Bornology.IsBounded B ∧ LocalOn A B

def Persists (A : Set Cover) (H : Cover) : Prop :=
  H ∈ A → ∀ B, Bornology.IsBounded B → ∀ᶠ K in 𝓝 H, AgreeOff B K H → K ∈ A

lemma persistence (hμ : Stationary μ) (hA : IsClosed A)
    (hl : IsLocal A) (hs : Stable μ A) :
    ∀ᵐ H ∂(μ : Measure Cover), Persists A H := by
  obtain ⟨B,hB,h⟩ := hl
  obtain ⟨r,hr⟩ := hB.subset_closedBall 0
  have hn (n : ℕ) : LocalOn A (closedBall 0 (max r n)) :=
    fun H K he => h H K (fun x hx => he x
      (closedBall_subset_closedBall (le_max_left _ _) (hr hx)))
  filter_upwards [ae_all_iff.mpr (fun n => persistence_ball hμ hA (hn n) hs)]
    with H hH hmem D hD
  obtain ⟨t,ht⟩ := hD.subset_closedBall 0
  obtain ⟨n,hn⟩ := exists_nat_gt t
  filter_upwards [hH n hmem] with K hK he
  exact hK fun x hx => he x (fun hx' => hx <|
    closedBall_subset_closedBall (hn.le.trans (le_max_right _ _)) (ht hx'))

theorem persistence_law (law : HasLaw) {ι : Type*} [Countable ι]
    (A : ι → Set Cover) (hA : ∀ i, IsClosed (A i)) (hl : ∀ i, IsLocal (A i)) :
    ∃ μ : ProbabilityMeasure Cover, Stationary μ ∧
      ∀ᵐ H ∂(μ : Measure Cover), ∀ i, Persists (A i) H := by
  obtain ⟨μ,hμ,hs⟩ := generic_law law A hA
  exact ⟨μ,hμ,ae_all_iff.mpr fun i => persistence hμ (hA i) (hl i) (hs i)⟩

end OAI.Geometry.PlaneColoring.Cover
