module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Head
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.Metrizable.Urysohn
import OAI.ArithmeticGeometry.Langlands.Viaduct.Gauge
import OAI.ArithmeticGeometry.Langlands.Viaduct.Joint.Pair
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.ScoreDegree

noncomputable section

open OAI.NumberTheory.Langlands

/-!
## Guessing for finitely many prizes

For P5 bridge:decision. A finite menu of random prizes; optimal decision observing g.
One can approach this optimum by claiming prize i on compact shard i of g-space
(and skipping outside).
-/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open _root_.MeasureTheory Set Filter
open scoped Function

variable {Ω K ι : Type} [MeasurableSpace Ω] [MeasurableSpace K] [Fintype ι] [Nonempty ι]

variable {m : Measure Ω} [IsFiniteMeasure m] {g : Ω → K} {T : ι → Ω → ℝ}

public theorem prize_partition (hg : Measurable g) (h : ∀ i, Integrable (T i) m) :
    Integrable (fun ω => ⨆ i, m[T i|MeasurableSpace.comap g inferInstance] ω) m ∧
    ∃ s : ι → Set K, (∀ i, MeasurableSet (s i)) ∧ Pairwise (Disjoint on s) ∧
      prize m g T = ∑ i, ∫ ω in g ⁻¹' s i, T i ω ∂m := by
  let := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  let f i := m[T i|MeasurableSpace.comap g inferInstance]
  have mf i : Measurable[MeasurableSpace.comap g inferInstance] (f i) :=
    stronglyMeasurable_condExp.measurable
  have sets i : MeasurableSet[MeasurableSpace.comap g inferInstance] {ω | (⨆ j, f j ω) ≤ f i ω} :=
    measurableSet_le (Measurable.iSup mf) (mf i)
  change ∀ i, ∃ s, MeasurableSet s ∧ g ⁻¹' s = {ω | (⨆ j, f j ω) ≤ f i ω} at sets
  choose s ms e using sets
  let : LocallyFiniteOrderBot ι := .ofIic _ (fun i => Finset.univ.filter (· ≤ i)) (by simp)
  let z := disjointed s
  have mz i : MeasurableSet (z i) := by
    dsimp only [z]
    rw [disjointed_eq_inter_compl]
    exact (ms i).inter (.iInter fun _ => .iInter fun _ => (ms _).compl)
  have dz : Pairwise (Disjoint on z) := disjoint_disjointed s
  have expand : (fun ω => ⨆ i, f i ω) = fun ω => ∑ i, (g ⁻¹' z i).indicator (f i) ω := by
    funext ω
    have : g ω ∈ ⋃ i, disjointed s i := by
      rw [iUnion_disjointed]
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => f i ω
      exact mem_iUnion.mpr ⟨i, show ω ∈ g ⁻¹' s i by rw [e]; exact ciSup_le hi⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp this
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), indicator_of_mem (show ω ∈ _ from hi)]
    · have hh : ω ∈ g ⁻¹' s i := disjointed_le s i hi
      rw [e] at hh
      exact le_antisymm hh (Finite.le_ciSup (fun i => f i ω) i)
    · intro j _ ne
      exact indicator_of_notMem (fun he : ω ∈ g ⁻¹' z j => disjoint_left.mp (dz ne) he hi) _
  have ints (i) (_ : i ∈ Finset.univ) : Integrable ((g ⁻¹' z i).indicator (f i)) m :=
    integrable_condExp.indicator (hg (mz i))
  change Integrable (fun ω => ⨆ i, f i ω) m ∧ _
  rw [expand]
  refine ⟨integrable_finsetSum _ ints, z, mz, dz, ?_⟩
  change (∫ ω, ⨆ i, f i ω ∂m) = _
  rw [expand, integral_finsetSum _ ints]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator (hg (mz i))]
  exact setIntegral_condExp hg.comap_le (h i) ⟨_, mz i, rfl⟩

/-- Upper bound, in terms of weights factoring through g with sum ≤ 1. -/
theorem le_prize (hg : Measurable g) (h : ∀ i, Integrable (T i) m)
    (hn : ∀ i, 0 ≤ᵐ[m] T i) (w : ι → Ω → ℝ)
    (hw : ∀ i, Measurable[MeasurableSpace.comap g inferInstance] (w i))
    (nw : ∀ i ω, 0 ≤ w i ω) (bd : ∀ ω, ∑ i, w i ω ≤ 1)
    {φ : Ω → ℝ} (hφ : Integrable φ m) (dom : ∀ᵐ ω ∂m, φ ω ≤ ∑ i, w i ω * T i ω) :
    ∫ ω, φ ω ∂m ≤ prize m g T := by
  let f i := m[T i|MeasurableSpace.comap g inferInstance]
  have iw i (F : Ω → ℝ) (hf : Integrable F m) : Integrable (fun ω => w i ω * F ω) m :=
    hf.bdd_mul ((hw i).mono hg.comap_le le_rfl).aestronglyMeasurable (c := 1)
      (.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (nw i ω)]
        exact (Finset.single_le_sum (f := fun j => w j ω) (fun j _ => nw j ω)
          (Finset.mem_univ i)).trans (bd ω))
  have pull i : ∫ ω, w i ω * T i ω ∂m = ∫ ω, w i ω * f i ω ∂m := by
    rw [← integral_condExp hg.comap_le]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left (hw i).stronglyMeasurable
      (iw i _ (h i)) (h i))
  have int i (_ : i ∈ Finset.univ) := iw i _ (h i)
  have int' i (_ : i ∈ Finset.univ) := iw i (f i) integrable_condExp
  refine (integral_mono_ae hφ (integrable_finsetSum _ int) dom).trans ?_
  rw [integral_finsetSum _ int]
  simp_rw [pull, ← integral_finsetSum _ int']
  refine integral_mono_ae (integrable_finsetSum _ int') (prize_partition hg h).1 ?_
  obtain ⟨i⟩ := ‹Nonempty ι›
  filter_upwards [show 0 ≤ᵐ[m] f i from condExp_nonneg (hn i)] with ω hi
  have top := Finite.le_ciSup (fun j => f j ω)
  calc
    _ ≤ ∑ j, w j ω * ⨆ k, f k ω :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (top j) (nw j ω)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (hi.trans (top i)) (bd ω)

open scoped _root_.Topology

variable [TopologicalSpace K] [CompactSpace K] [BorelSpace K] [SecondCountableTopology K]
  [T2Space K]

omit [IsFiniteMeasure m] in
theorem shard (hg : Measurable g) {f : Ω → ℝ} (h : Integrable f m) (hn : 0 ≤ᵐ[m] f)
    {s : Set K} (hs : MeasurableSet s) {r : ℝ} (hr : r < ∫ ω in g ⁻¹' s, f ω ∂m) :
    ∃ u ⊆ s, IsCompact u ∧ r < ∫ ω in g ⁻¹' u, f ω ∂m := by
  rcases lt_or_ge r 0 with neg | pos
  · exact ⟨∅, empty_subset _, isCompact_empty, by simpa⟩
  let μ := (m.withDensity fun ω => ENNReal.ofReal (f ω)).map g
  have eq {t} (ht : MeasurableSet t) :
      μ t = ENNReal.ofReal (∫ ω in g ⁻¹' t, f ω ∂m) := by
    rw [Measure.map_apply hg ht, withDensity_apply _ (hg ht),
      ofReal_integral_eq_lintegral_ofReal h.integrableOn (ae_restrict_of_ae hn)]
  have : IsFiniteMeasure μ := ⟨by rw [eq .univ]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨u, sub, hu, hlt⟩ := hs.exists_lt_isCompact
    (show ENNReal.ofReal r < μ s by
      rw [eq hs, ENNReal.ofReal_lt_ofReal_iff_of_nonneg pos]; exact hr)
  refine ⟨u, sub, hu, ?_⟩
  rwa [eq hu.measurableSet, ENNReal.ofReal_lt_ofReal_iff_of_nonneg pos] at hlt

theorem prize_shards (hg : Measurable g) (h : ∀ i, Integrable (T i) m)
    (hn : ∀ i, 0 ≤ᵐ[m] T i) {r : ℝ} (hr : r < prize m g T) :
    ∃ u v : ι → Set K, (∀ i, IsCompact (u i)) ∧ (∀ i, IsOpen (v i)) ∧
      (∀ i, u i ⊆ v i) ∧ Pairwise (Disjoint on v) ∧
      r < ∑ i, ∫ ω in g ⁻¹' (u i), T i ω ∂m := by
  obtain ⟨s, ms, ds, e⟩ := (prize_partition hg h).2
  let ε := (prize m g T - r) / Fintype.card ι
  have hp : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he : 0 < ε := div_pos (sub_pos.mpr hr) hp
  choose u sub hu hlt using fun i => shard hg (h i) (hn i) (ms i) (sub_lt_self _ he)
  have sep : Pairwise (Disjoint on fun i => 𝓝ˢ (u i)) :=
    fun i j ne => disjoint_nhdsSet_nhdsSet (hu _).isClosed (hu _).isClosed
      ((ds ne).mono (sub _) (sub _))
  obtain ⟨v, hv, dv⟩ := sep.exists_mem_filter_of_disjoint
  refine ⟨u, fun i => interior (v i), hu, fun _ => isOpen_interior,
    fun i => subset_interior_iff_mem_nhdsSet.mpr (hv i),
    fun _ _ ne => (dv ne).mono interior_subset interior_subset, ?_⟩
  have b := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hlt i)
  simpa [Finset.sum_sub_distrib, ← e, ε, mul_div_cancel₀ _ hp.ne'] using b

end OAI.ArithmeticGeometry.Langlands.Viaduct

/-!
## Decision theorem

For P5 bridge:decision. The optimal value for high choices and a low pin is
exactly the expected maximum of the prizes predicted on observing motion.
Here we assume a majorization coming from the comparison theorem.
-/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open Probability.Langlands

open _root_.MeasureTheory Set Filter

variable {W : Ac.{0}} [Tensor W] {C M H L : WireSys W} {X : W}
variable {K : Type} {Ω : Type} [TopologicalSpace Ω]
variable [MeasurableSpace K] [MeasurableSpace Ω]
variable {ι : Type} [Fintype ι]

namespace Joint

variable (J : Joint H L Ω)

omit [MeasurableSpace Ω] in
theorem chance_nonneg (y : L.pred X) (x : H.pred X) (ω : Ω) :
    0 ≤ J.chance y x ω :=
  div_nonneg (rk_nonneg _) (by rw [← (J.right ω).rk_app]; exact rk_nonneg _)

public theorem integrable [OpensMeasurableSpace Ω] {m : Measure Ω} {T : Ω → ℝ}
    (h : Integrable T m) {y : L.pred X} (hy : 0 < rk y) (x : H.pred X) :
    Integrable (fun ω => J.chance y x ω * T ω) m := by
  refine h.bdd_mul (c := 1)
    (((J.overlap x y).div_const _).measurable.aestronglyMeasurable) (.of_forall fun ω => ?_)
  change ‖J.chance y x ω‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (chance_nonneg ..), chance, div_le_one hy]
  exact (rk_mono inf_le_right).trans_eq ((J.right ω).rk_app y)

/-- Dominate unnormalized chances by pairing a high flag of mass `rk y`. -/
def Curtain [H.Complete] (g : Ω → K) : Prop :=
  ∀ ⦃X : W⦄ (y : L.pred X), ∃ F : Ω → Score (H.pred X),
    (∀ ω, (F ω).L1 ∧ 0 ≤ F ω ∧ (F ω).mean = rk y) ∧
    (∀ ω x, rk ((J.left ω) x ⊓ (J.right ω) y) ≤ (F ω).pair (.ind x)) ∧
    ∀ x, Measurable[MeasurableSpace.comap g inferInstance] fun ω => (F ω).pair (.ind x)

end Joint

omit [Fintype ι] in
theorem direct_sum {A : Type} [CompleteLattice A] [Ranked A] [CutOK A]
    {F : Score A} (h : F.L1) (hn : 0 ≤ F)
    {x : ι → A} {s : Finset ι} (hs : s.SupIndep x) :
    ∑ i ∈ s, F.pair (.ind (x i)) ≤ F.mean := by
  classical
  have ge : F.ge 0 = ⊤ := by
    simpa [Score.zero_def] using Score.le_def.mp hn 0
  calc
    _ ≤ F.pair (.ind (s.sup x)) := by
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha IH =>
        have d := hs (Finset.subset_insert ..) (Finset.mem_insert_self ..) ha
        rw [Finset.sum_insert ha, Finset.sup_insert]
        refine (add_le_add le_rfl (IH (hs.subset (Finset.subset_insert ..)))).trans ?_
        simpa [d.eq_bot] using Score.supermodular_pair_ind h (x a) (s.sup x)
    _ ≤ callPayoff F.law 0 := by simpa using Score.pair_ind_sub_le_call h (s.sup x) 0
    _ = _ := by simpa [ge] using (Score.pair_ind_ge h 0).symm

theorem label_choices (q : H.Label X K) (v : ι → Set K) (mv : ∀ i, MeasurableSet (v i))
    (dv : Pairwise (Function.onFun Disjoint v)) :
    Finset.univ.SupIndep (fun i => q.cell (v i)) := by
  intro s _ i _ hi
  suffices Disjoint (q.cell (v i)) (q.cell (v i)ᶜ) by
    refine this.mono_right (Finset.sup_le fun j hj => ?_)
    rw [← inf_eq_left, ← q.cell_inter (mv j) (mv i).compl, inter_eq_left.mpr]
    exact (dv (ne_of_mem_of_not_mem hj hi)).subset_compl_right
  rw [disjoint_iff, ← q.cell_inter (mv i) (mv i).compl, inter_compl_self, q.cell_empty]

variable [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [BorelSpace K]
  [SecondCountableTopology K] [CompactSpace K] [T2Space K]
variable [OpensMeasurableSpace Ω] {m : Measure Ω} [IsFiniteMeasure m]
variable {J : Joint H L Ω} {c : C.Emb M} {i : M.Emb H} {j : M.Emb L}
  {a : M.RightAct K} {g : Ω → K}

theorem Pose.decisionCore [H.Complete] (p : Pose J c i j a g) (curtain : J.Curtain g) :
    J.Decision g m := by
  intro I _ _ T h hn
  have hg := p.continuous.measurable
  constructor
  · rintro _ ⟨X, y, x, hy, dx, rfl⟩
    obtain ⟨F, b, major, meas⟩ := curtain y
    let w r ω := (F ω).pair (.ind (x r)) / rk y
    have dom r ω : J.chance y (x r) ω ≤ w r ω :=
      div_le_div_of_nonneg_right (major ..) hy.le
    refine le_prize hg h hn w (fun r => (meas _).div_const _)
      (fun r ω => (J.chance_nonneg ..).trans (dom r ω)) ?_
      (integrable_finsetSum _ fun r _ => J.integrable (h r) hy (x r)) ?_
    · intro ω
      dsimp only [w]
      rw [← Finset.sum_div, div_le_one hy]
      exact (direct_sum (b ω).1 (b ω).2.1 dx).trans_eq (b ω).2.2
    · filter_upwards [ae_all_iff.mpr hn] with ω hω
      exact Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (dom r ω) (hω r)
  · intro b hb
    by_contra! bad
    obtain ⟨u, v, hu, hv, sub, dv, ht⟩ := prize_shards hg h hn bad
    obtain ⟨X, q, hq⟩ := p.gauge
    obtain ⟨y, hy, incl⟩ := p.pin hq hu hv sub
    let x r := i (q.cell (v r))
    have dx : Finset.univ.SupIndep x :=
      label_choices (i.label q) v (fun r => (hv r).measurableSet) dv
    specialize hb ⟨X, y, x, hy, dx, rfl⟩
    refine ht.not_ge (le_trans ?_ hb)
    rw [integral_finsetSum _ fun r _ => J.integrable (h r) hy (x r)]
    refine Finset.sum_le_sum fun r _ => ?_
    have hs := hg (hu r).measurableSet
    rw [← integral_indicator hs]
    refine integral_mono_ae ((h r).indicator hs) (J.integrable (h r) hy (x r)) ?_
    filter_upwards [hn r] with ω hω
    change (g ⁻¹' u r).indicator (T r) ω ≤ _
    by_cases he : ω ∈ g ⁻¹' u r
    · have : J.chance y (x r) ω = 1 := by
        simp [Joint.chance, x, inf_eq_right.mpr (incl r ω he), hy.ne']
      rw [indicator_of_mem he, this, one_mul]
    · rw [indicator_of_notMem he]
      exact mul_nonneg (J.chance_nonneg ..) hω

end OAI.ArithmeticGeometry.Langlands.Viaduct

/-!
## Transporting mean tests

A shadow majorizes against a low indicator by a horizontal reading.
It allows both the decision theorem and the transfer of tests to
any measure preserving motion.
-/

@[expose] public section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open _root_.MeasureTheory Set Filter

variable {W : Ac.{0}} [Tensor W] {C M H L : WireSys W} {X : W}
variable {K : Type} {Ω : Type} [TopologicalSpace Ω]
variable [H.Complete] [L.Complete] {J : Joint H L Ω}
  {F : Score (H.pred X)} {t : ℝ}

private theorem layer [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [CompactSpace Ω]
    {m : Measure Ω} [IsProbabilityMeasure m] (hF : F.Bounded)
    (test : ∀ y, ∫ ω, J.pair ω F (.ind y) ∂m ≤ t * rk y)
    {G : Score (L.pred X)} (hG : G.Bounded) (hn : 0 ≤ G) :
    (∫ ω, J.pair ω F G ∂m) ≤ t * G.mean := by
  obtain ⟨h, e⟩ := J.pair_by_layer m hF hG
  obtain ⟨h', e'⟩ := J.pair_by_layer m (Score.bounded_constant t) hG
  rw [e]
  refine (integral_mono h h' ?_).trans_eq ?_
  · intro r
    dsimp only
    split
    · rename_i hr
      have ge : G.ge r = ⊤ := by simpa [Score.zero_def, hr] using Score.le_def.mp hn r
      simp only [ge]
      have mass ω : (J.world ω).mass X = H.mass X := ((J.left ω).mass_eq X).symm
      simp [Joint.pair, mass]
    · simpa [Joint.pair] using test (G.ge r)
  · rw [← e']
    simp [Joint.pair]

variable [M.Complete] [Group K]
  {i : M.Emb H} {j : M.Emb L} {a : M.RightAct K} {g : Ω → K}

/-- Majorize using a horizontal score on the low side (to be read in high via motion). -/
def Joint.Shadow (J : Joint H L Ω) (i : M.Emb H) (a : M.RightAct K) (g : Ω → K) : Prop :=
  ∀ ⦃X : W⦄ (y : L.pred X), ∃ G : Score (M.pred X),
    G.Bounded ∧ 0 ≤ G ∧ G.mean = rk y ∧
      ∀ (F : Score (H.pred X)), F.Bounded → ∀ ω, J.pair ω F (.ind y) ≤
        F.pair (seen i a (g ω) G)

namespace Pose
variable [TopologicalSpace K] [MeasurableSpace K] {c : C.Emb M} (p : Pose J c i j a g)
include p

theorem pair_seen (ω : Ω) (F : Score (H.pred X)) (G : Score (M.pred X)) :
    F.pair (seen i a (g ω) G) = J.pair ω F ((j.rankHom X).mapScore G) := by
  have e : ((J.right ω).rankHom X).mapScore ((j.rankHom X).mapScore G) =
      ((J.left ω).rankHom X).mapScore (seen i a (g ω) G) :=
    Score.ext (funext fun _ => p.shift ω _)
  rw [Joint.pair, e]
  simp

variable [CompactSpace Ω] [T2Space K]

theorem continuous_pair_seen (onto : Function.Surjective g)
    (hF : F.L2) {G : Score (M.pred X)} (hG : G.L2) :
    Continuous (fun k => F.pair (seen i a k G)) := by
  apply (p.continuous.isClosedMap.isQuotientMap p.continuous onto).continuous_iff.mpr
  simp only [Function.comp_def, p.pair_seen]
  exact J.continuous_pair hF (hG.mapScore _)

variable [BorelSpace K]

private theorem curtain (onto : Function.Surjective g) (shadow : J.Shadow i a g) :
    J.Curtain g := by
  intro X y
  obtain ⟨G, hG, n, r, major⟩ := shadow y
  refine ⟨fun ω => seen i a (g ω) G, fun ω => ⟨hG.l2.l1.mapScore _, ?_, ?_⟩, ?_, ?_⟩
  · unfold seen
    simpa using ((i.comp (a.act (g ω))).rankHom X).mapScore_mono n
  · simp [seen, r]
  · intro ω x
    rw [← J.pair_ind_ind, Score.pair_comm]
    exact major _ (Score.bounded_ind _) _
  · intro x
    simp_rw [Score.pair_comm _ (.ind _)]
    have h := p.continuous_pair_seen onto (Score.bounded_ind x).l2 hG.l2
    exact h.measurable.comp (show Measurable[MeasurableSpace.comap g inferInstance] g from
      fun _ h => ⟨_, h, rfl⟩)

variable [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {m v : Measure Ω}
  [IsProbabilityMeasure m] [IsProbabilityMeasure v]

theorem transfer (onto : Function.Surjective g) (shadow : J.Shadow i a g)
    (hm : J.Test (i.comp c) m) (hv : v.map g = m.map g) :
    J.Test (i.comp c) v := by
  intro X F t hF h y
  obtain ⟨G, hG, n, r, major⟩ := shadow y
  let P := (j.rankHom X).mapScore G
  have hP : P.Bounded := hG.mapScore _
  have slice ω : J.pair ω F (.ind y) ≤ J.pair ω F P :=
    (major _ hF ω).trans_eq (p.pair_seen ω F G)
  refine (integral_mono (J.integrable_pair hF.l2 (Score.bounded_ind _).l2)
    (J.integrable_pair hF.l2 hP.l2) slice).trans ?_
  have change (μ : Measure Ω) :
      ∫ ω, J.pair ω F P ∂μ = ∫ k, F.pair (seen i a k G) ∂(μ.map g) := by
    rw [integral_map p.continuous.measurable.aemeasurable
      (p.continuous_pair_seen onto hF.l2 hG.l2).measurable.aestronglyMeasurable]
    simp only [p.pair_seen, P]
  rw [change v, hv, ← change m, ← show P.mean = rk y by simp [P, r]]
  exact layer hF (hm hF h) hP (by simpa [P] using (j.rankHom X).mapScore_mono n)

theorem decision [IsTopologicalGroup K] [SecondCountableTopology K] [CompactSpace K]
    (onto : Function.Surjective g) (shadow : J.Shadow i a g) : J.Decision g m :=
  p.decisionCore (p.curtain onto shadow)

end Pose
end OAI.ArithmeticGeometry.Langlands.Viaduct
