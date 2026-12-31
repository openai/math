module

public import OAI.CategoryTheory.Langlands.Witness.Approx

import OAI.CategoryTheory.Langlands.Witness.Haar
import OAI.NumberTheory.Langlands.Meter.TagMap
import OAI.NumberTheory.Langlands.RankPP.RankComplete

/-!
# Correcting a Haar label

Tags on an auxiliary wire combine all the translates of the original
label into one new Haar label. Near-equivariance of the tag index on
a *finite partition* is enough to make the equivariance defect of
the new label small. Meanwhile it remains close on sets for which
the original equivariance defect was small.
-/

open MeasureTheory Filter
open scoped Topology

namespace OAI.CategoryTheory.Langlands.Witness

open MeasureTheory.Langlands NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] {S : WireSys C}
  {X Y : C}
  {G : Type*} [MeasurableSpace G]

theorem sum_bound {ι : Type*} (s : Finset ι) {a b : ι → S.pred X} (c : ι → ℝ)
    (h : ∀ i, dist (a i) (b i) ≤ c i) :
    dist (s.sup a) (s.sup b) ≤ ∑ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hi]
    exact (le_add_of_nonneg_right dist_nonneg).trans
      ((dist_sup_add_dist_inf ..).trans (add_le_add (h _) ih))

section
variable [S.Independent]

theorem compare_tags
    (hX : S.mass X = 1) (hY : S.mass Y = 1) {x : G → S.pred X}
    {m n : S.Label Y G} {a b : S.pred (X ⊗ₒ Y)}
    (ha : m.IsTag (S.pair X Y).swap x a) (hb : n.IsTag (S.pair X Y).swap x b)
    {ι : Type*} [Fintype ι] {V : ι → Set G} (hm : ∀ i, MeasurableSet (V i))
    (hd : Pairwise (Function.onFun Disjoint V)) (hu : (⋃ i, V i) = Set.univ)
    (c : ι → S.pred X) {δ ε : ℝ} (hc : ∀ i g, g ∈ V i → dist (x g) (c i) ≤ δ)
    (herr : ∀ i, dist (m.cell (V i)) (n.cell (V i)) ≤ ε) :
    dist a b ≤ δ + Fintype.card ι * ε + δ := by
  have := prob_of_mass hY m
  have := prob_of_mass hY n
  let P := (S.pair X Y).swap
  have hm' : ∀ i ∈ Finset.univ, MeasurableSet (V i) := fun i _ => hm i
  have hu' : (⋃ i ∈ Finset.univ, V i) = Set.univ := by simpa
  rw [← ha.splits.decompose hm' hu', ← hb.splits.decompose hm' hu']
  refine (sum_bound _ (fun i => m.measure.real (V i) * δ + ε + n.measure.real (V i) * δ) ?_).trans ?_
  · intro i
    have hci g (hg : g ∈ V i) : rdist (x g) (c i) ≤ δ := hc i g hg
    refine (dist_triangle4 _ (P.rect (m.cell (V i)) (c i)) (P.rect (n.cell (V i)) (c i)) _).trans
      (add_le_add (add_le_add (ha.rdist_rect_le (hm i) (.of_forall hci)) ?_)
        ((dist_comm ..).trans_le (hb.rdist_rect_le (hm i) (.of_forall hci))))
    unfold IndepPair.rect
    refine (le_add_of_nonneg_left dist_nonneg).trans ((dist_sup_add_dist_inf ..).trans ?_)
    rw [dist_self, add_zero]
    change rdist (S.rankLCyl X _) (S.rankLCyl X _) ≤ _
    rw [RankHom.rdist_apply, S.rankLCyl_scale, hX, one_mul]
    exact herr i
  · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← measureReal_iUnion_fintype hd hm, ← measureReal_iUnion_fintype hd hm, hu]
    simp

end

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    (r : S.RightAct G)

noncomputable def shift (m : S.Label X G) (g : G) : S.Label X G :=
  ((r.act g).label m).map _ (measurable_mul_const g)

theorem cell_shift (m : S.Label X G) (g : G) {U} (hU : MeasurableSet U) :
    (shift r m g).cell U = slice r m U g := Meter.cell_map _ hU

variable [CompactSpace G]

theorem slice_cont (hc : r.IsContinuous) {m : S.Label X G}
    (hm : m.measure = haarProb G) {U} (hU : MeasurableSet U) :
    Continuous (slice r m U) := by
  refine continuous_iff_continuousAt.mpr fun g => tendsto_iff_dist_tendsto_zero.mpr ?_
  let p (g : G) := m.cell ((· * g) ⁻¹' U)
  have hp : Tendsto (fun h => dist (p h) (p g)) (𝓝 g) (𝓝 0) := by
    refine (tendsto_shift hU g).congr (fun h => ?_)
    simp only [p, dist_eq_rdist, m.rdist_cell (hU.preimage (measurable_mul_const h))
      (hU.preimage (measurable_mul_const g)), hm]
  have h := hp.add (tendsto_iff_dist_tendsto_zero.mp ((hc (p g)).tendsto g))
  rw [zero_add] at h
  refine squeeze_zero (fun _ => dist_nonneg) (fun x => ?_) h
  refine (dist_triangle _ (r.act x (p g)) _).trans ?_
  exact add_le_add ((r.act x).dist_app ..).le le_rfl

variable [SecondCountableTopology G] [S.Independent] [S.Complete]

theorem combine (hc : r.IsContinuous)
    {m : S.Label X G} (hm : m.measure = haarProb G)
    (hY : S.mass Y = 1) (n : S.Label Y G) :
    ∃ k : S.Label (X ⊗ₒ Y) G, k.measure = haarProb G ∧
      ∀ U, MeasurableSet U →
        n.IsTag (S.pair X Y).swap (slice r m U) (k.cell U) := by
  let P := (S.pair X Y).swap
  let a (U : Set G) := n.tag P (slice r m U)
  have ht {U} (hU : MeasurableSet U) : n.IsTag P (slice r m U) (a U) :=
    n.isTag_tag P (slice_cont r hc hm hU).aestronglyMeasurable
  refine ⟨Meter.ofCell a (haarProb G) ?_ ?_ ?_ ?_ ?_, rfl, fun U hU => ?_⟩
  · exact (ht .empty).unique ((n.isTag_bot P).congr
      (.of_forall fun g => by simp [← cell_shift _ _ _ MeasurableSet.empty]))
  · exact (ht .univ).unique ((n.isTag_top P).congr
      (.of_forall fun g => by simp [← cell_shift _ _ _ MeasurableSet.univ]))
  · intro U V hU hV
    refine (ht (hU.inter hV)).unique (((ht hU).inf (ht hV)).congr (.of_forall fun g => ?_))
    dsimp only
    rw [← cell_shift _ _ _ hU, ← cell_shift _ _ _ hV, ← cell_shift _ _ _ (hU.inter hV),
      Meter.cell_inter _ hU hV]
  · intro U V hU hV
    refine (ht (hU.union hV)).unique (((ht hU).sup (ht hV)).congr (.of_forall fun g => ?_))
    dsimp only
    rw [← cell_shift _ _ _ hU, ← cell_shift _ _ _ hV, ← cell_shift _ _ _ (hU.union hV),
      Meter.cell_union _ hU hV]
  · intro U hU
    have := prob_of_mass hY n
    rw [S.rk_bot, sub_zero, (ht hU).rk_eq S.rk_bot]
    simp [rk_slice r m hU, hm, measureReal_def]
  · rw [Meter.cell_ofCell hU]
    exact ht hU

theorem tag_slice (hc : r.IsContinuous)
    {m : S.Label X G} (hm : m.measure = haarProb G)
    {n : S.Label Y G} {k : S.Label (X ⊗ₒ Y) G}
    (ht : ∀ U, MeasurableSet U →
        n.IsTag (S.pair X Y).swap (slice r m U) (k.cell U))
    {U} (hU : MeasurableSet U) (g : G) :
    (shift r n g).IsTag (S.pair X Y).swap (slice r m U) (slice r k U g) := by
  let P := (S.pair X Y).swap
  let n' := (r.act g).label n
  have hread : n'.Read (shift r n g) (· * g) := n'.read_map ..
  have hu := (shift r n g).isTag_tag P (slice_cont r hc hm hU).aestronglyMeasurable
  suffices (shift r n g).tag P (slice r m U) = slice r k U g from this ▸ hu
  refine (hread.isTag hu).unique ?_
  have hpush := (ht _ (hU.preimage (measurable_mul_const g))).push (Q := P)
    ((r.act g).rankHom Y) ((r.act g).rankHom X) ((r.act g).rankHom (X ⊗ₒ Y))
    (by intro u v; unfold P; simp only [IndepPair.swap_rect, WireSys.pair_rect]
        exact (r.act g).app_rect ..)
  exact hpush.congr (.of_forall fun h => (slice_mul r m U h g).symm)

variable [T2Space G] [S.HasTransverse]

/-- One correction step for finitely many tests. -/
public theorem correct (hc : r.IsContinuous) (hi : Function.Injective r.act)
    (hX : S.mass X = 1) {m : S.Label X G} (hm : m.measure = haarProb G)
    {ι : Type*} [Finite ι] (T : ι → Set G) (hT : ∀ i, MeasurableSet (T i))
    (ε : ℝ) (he : 0 < ε) :
    ∃ Y, S.mass Y = 1 ∧
      ∃ k : S.Label (X ⊗ₒ Y) G, k.measure = haarProb G ∧
        (∀ i g, dist (slice r k (T i) g) (k.cell (T i)) ≤ ε) ∧
        ∀ U, MeasurableSet U → ∀ c,
          (∀ g, dist (slice r m U g) (m.cell U) ≤ c) →
          dist (k.cell U) (S.ten.cyl Y (m.cell U)) ≤ c := by
  have hd : 0 < ε / 3 := by positivity
  let B g := {x | ∀ i, dist (slice r m (T i) x) (slice r m (T i) g) ≤ ε / 3}
  have hB g : B g ∈ 𝓝 g := eventually_all.mpr fun i =>
    ((tendsto_iff_dist_tendsto_zero.mp ((slice_cont r hc hm (hT i)).tendsto g)).eventually
      (ge_mem_nhds hd))
  obtain ⟨N, V, c, hV, hf, hdis, hu, hsub⟩ := exists_partition B hB
  let η := (ε / 3) / (N+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨Y, hY, n, hn⟩ := approx r hc hi V hV hf η hη
  obtain ⟨k, hk, ht⟩ := combine r hc hm hY n
  refine ⟨Y, hY, k, hk, fun i g => ?_, fun U hU b hb => ?_⟩
  · refine (compare_tags hX hY (ε := η) (δ := ε/3)
      (tag_slice r hc hm ht (hT i) g) (ht _ (hT i)) hV hdis hu
      (fun j => slice r m (T i) (c j))
      (fun j _ hx => hsub j hx i)
      (fun j => by rw [cell_shift r n g (hV j)]; exact hn j g)).trans ?_
    have hp : η * (N+1 : ℝ) = ε/3 := div_mul_cancel₀ _ (by positivity)
    rw [Fintype.card_fin]
    linarith only [hp, hη]
  · have := prob_of_mass hY n
    have hh := (ht _ hU).rdist_rect_le (c := m.cell U) (r := b)
      .univ (.of_forall fun g _ => hb g)
    simp only [Meter.cell_univ, inf_top_eq, IndepPair.top_rect, probReal_univ, one_mul] at hh
    exact hh

end OAI.CategoryTheory.Langlands.Witness
