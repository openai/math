module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Geometry
import OAI.NumberTheory.Langlands.BlochKato.TP.GentleOps
import OAI.NumberTheory.Langlands.BlochKato.TP.Bump
import OAI.Probability.Langlands.JordanApproximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Localization of test splits

Lift each endpoint to (time-group element, depth). Thus bounds on its
depth are open conditions despite jumps in anchor representative.
At full-positive pair heights, shave a little for slack; find witnesses
locally uniformly; then cut anchors on finitely many patches.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped NNReal

open Set Filter Topology _root_.MeasureTheory

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Chart

open Probability.Langlands

open scoped Classical

theorem pane_basis [T2Space K] (X : Anchor K)
    {z : TimeGroup K × ℝ} {V} (hv : V ∈ 𝓝 z) :
    ∃ U ∈ 𝓝 z, Pane {a | (a, X a) ∈ U} ∧ U ⊆ V := by
  obtain ⟨S,hS,T,hT,h⟩ := mem_nhds_prod_iff.mp hv
  obtain ⟨A,haS,ha,haz⟩ := mem_nhds_iff.mp hS
  obtain ⟨F,hf,_,he,hu⟩ := gentle_urysohn isCompact_singleton ha
    (singleton_subset_iff.mpr haz)
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hT
  let f (x : TimeGroup K × ℝ) := min (F x.1) (ε - dist x.2 z.2)
  have cf : Continuous f :=
    (hf.continuous.comp continuous_fst).min (by fun_prop)
  have fz : 0 < f z := by simp [f, he, hε]
  let g (a : TimeGroup K) := f (a, X a)
  have mg : Measurable g := F.measurable.min
    (measurable_const.sub (X.measurable.dist measurable_const))
  have cg : Cylindrical g :=
    hf.choose_spec.onLevel.cylindrical.map₂ X.cylindrical (fun x y ↦ min x (ε - dist y z.2))
  obtain ⟨t,ht,h0,hfz⟩ := (dense_measure_level_zero (μ := TimeGroup.kappa K) mg).exists_between fz
  refine ⟨f ⁻¹' Ioi t, cf.continuousAt.preimage_mem_nhds (lt_mem_nhds hfz), ?_, ?_⟩
  · refine Pane.of_boundary g (Ioi t) (measurableSet_Ioi.preimage mg) ?_
      (cg.map _) ?_
    · exact X.jordan.mono fun a ca ↦
        cf.continuousAt.comp (continuousAt_id.prodMk_nhds ca)
    · simpa [frontier_Ioi, ae_iff] using ht
  · intro x hx
    obtain ⟨hx, hx'⟩ := lt_min_iff.mp (show 0 < f x from h0.trans hx)
    exact h ⟨haS (hu _ hx), hb (sub_pos.mp hx')⟩

abbrev PairBox (K : Type) :=
  (TimeGroup K × ℝ) × (TimeGroup K × ℝ)

def box (X Y : Anchor K) (d : ℝ) : Set (PairBox K) :=
  closure {z | ∃ a b, d < X a ∧ d < Y b ∧ z = ((a, X a), (b, Y b))}

lemma on_box {X Y : Anchor K} {d : ℝ} {P : PairBox K → Prop} (hc : IsClosed {z | P z})
    (hp : ∀ a b, d < X a → d < Y b → P ((a, X a), (b, Y b))) :
    ∀ z ∈ box X Y d, P z :=
  fun _ hz ↦ closure_minimal (by rintro _ ⟨_,_,ha,hb,rfl⟩; exact hp _ _ ha hb) hc hz

lemma boxes {X Y : Anchor K} {d : ℝ} : ∀ z ∈ box X Y d, d ≤ z.1.2 ∧ d ≤ z.2.2 :=
  on_box (by rw [ofPred_and]; exact
    (isClosed_le continuous_const (by fun_prop)).inter (isClosed_le continuous_const (by fun_prop))) fun _ _ ha hb ↦ ⟨ha.le,hb.le⟩

lemma compact_box [T2Space K] (X Y : Anchor K) {d : ℝ} (hd : 0 < d) :
    IsCompact (box X Y d) := by
  obtain ⟨A,hA⟩ := X.bdd
  obtain ⟨B,hB⟩ := Y.bdd
  have hc := (X.hasCompactSupport.prod (isCompact_Icc (a := -A) (b := A))).prod
    (Y.hasCompactSupport.prod (isCompact_Icc (a := -B) (b := B)))
  apply hc.of_isClosed_subset isClosed_closure (closure_minimal _ hc.isClosed)
  rintro _ ⟨a,b,ha,hb,rfl⟩
  exact ⟨⟨subset_tsupport _ (hd.trans ha).ne', abs_le.mp (hA a)⟩,
    subset_tsupport _ (hd.trans hb).ne', abs_le.mp (hB b)⟩

def shave (X : Anchor K) (d : ℝ) : Anchor K :=
  Anchor.map X (fun t ↦ max (t - |d|) 0) (by fun_prop) (by simp)

lemma shave_nonneg (X : Anchor K) (d : ℝ) : 0 ≤ shave X d :=
  fun _ ↦ le_max_right ..

lemma shave_le {X : Anchor K} (hx : 0 ≤ X) (d : ℝ) : shave X d ≤ X :=
  fun a ↦ max_le (sub_le_self _ (abs_nonneg d)) (hx a)

lemma deficit {X : Anchor K} (hx : 0 ≤ X) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in 𝓝[>] 0, Anchor.width X < Anchor.width (shave X d) + ε := by
  have ht : Tendsto (fun d ↦ Anchor.width (shave X d)) (𝓝[>] 0) (𝓝 (Anchor.width X)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun d ↦ (shave X d).integrable.1)
      (.of_forall fun d ↦ .of_forall fun a ↦ ?_) X.integrable
      (.of_forall fun a ↦ ?_)
    · simpa [abs_of_nonneg (show 0 ≤ shave X d a from shave_nonneg X d a)] using shave_le hx d a
    · simpa [shave, ContinuousWithinAt, show 0 ≤ X a from hx a] using
        (show Continuous (fun d ↦ max (X a - |d|) 0) by fun_prop).continuousWithinAt
          (x := 0) (s := Ioi 0)
  exact (ht.add_const ε).eventually (lt_mem_nhds (lt_add_of_pos_right _ he))

lemma pane_all {ι : Type*} [Finite ι] {p : ι → TimeGroup K → Prop}
    (hp : ∀ i, Pane {a | p i a}) :
    Pane {a | ∀ i, p i a} := by
  have h (s : Set ι) (hs : s.Finite) : Pane {a | ∀ i ∈ s, p i a} := by
    induction s, hs using Set.Finite.induction_on with
    | empty => simpa using (Pane.univ (K := K))
    | @insert i s _ _ ih =>
      simpa [Set.inter_def] using (hp i).inter ih
  simpa using h _ Set.finite_univ

lemma segments {X : Anchor K} (hx : 0 ≤ X) {ε d : ℝ} (hd : 0 < d)
    (hdef : Anchor.width X < Anchor.width (shave X d) + ε)
    {ι : Type} [Fintype ι] (p : ι → Set (TimeGroup K)) (hp : ∀ i, Pane (p i)) :
    ∃ (m : ℕ) (x : Fin m → Anchor K), X.Segments ε x ∧
      ∀ i, ∃ a, d < X a ∧ ∀ b, 0 < x i b →
        x i b = X b - d ∧ ∀ j, a ∈ p j → b ∈ p j := by
  let code (a : TimeGroup K) := {j | a ∈ p j}
  let S := code '' {a | d < X a}
  let m := Fintype.card S
  let e : Fin m ≃ S := (Fintype.equivFin S).symm
  let P (i : Fin m) := {a | code a = ↑(e i)}
  have hP (i) : Pane (P i) := by
    simp only [P, Set.ext_iff, code, mem_ofPred]
    apply pane_all
    intro j
    by_cases h : j ∈ (e i).val
    · simpa [h] using hp j
    · simpa [h, Set.compl_def] using (hp j).compl
  let x (i) := (hP i).cut (shave X d)
  have uniq {a i j} (hi : a ∈ P i) (hj : a ∈ P j) : i = j :=
    e.injective (Subtype.ext ((mem_ofPred.mp hi).symm.trans hj))
  have he : ∑ i, x i = shave X d := by
    ext a
    simp only [Voice.sum_apply, x, Pane.cut_apply]
    by_cases h : d < X a
    · obtain ⟨i,hi⟩ := e.surjective ⟨_,a,h,rfl⟩
      have ha : a ∈ P i := by simp [P,hi]
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), indicator_of_mem ha]
      exact fun _ _ hne ↦ indicator_of_notMem (fun hh ↦ hne (uniq hh ha)) _
    · simp [shave, indicator, abs_of_pos hd, not_lt.mp h]
  have hn (i) : 0 ≤ x i := fun a ↦ indicator_nonneg (fun b _ ↦ shave_nonneg X d b) _
  refine ⟨m,x,⟨hn,?_, he ▸ shave_le hx d, he ▸ hdef⟩, ?_⟩
  · intro i j hij
    refine le_antisymm ?_ (le_inf (hn i) (hn j))
    intro a
    by_cases hi : a ∈ P i
    · exact inf_le_of_right_le (indicator_of_notMem (fun hj ↦ hij (uniq hi hj)) _).le
    · exact inf_le_of_left_le (indicator_of_notMem hi _).le
  · intro i
    obtain ⟨a,ha,ea⟩ := (e i).property
    refine ⟨a,ha,fun b hb ↦ ?_⟩
    have h : b ∈ P i := by by_contra h; simp [x,h] at hb
    simp [x, h, shave, abs_of_pos hd] at hb
    refine ⟨by simp [x,h,shave,abs_of_pos hd,hb.le], fun _ hj ↦ ?_⟩
    exact (show code a ⊆ code b from (ea.trans (mem_ofPred.mp h).symm).subset) hj

def Works (X Y : Anchor K) (H : Anchor K → Anchor K → Prop) (d : ℝ)
    (U : Set (PairBox K)) : Prop :=
  ∀ x y : Anchor K, 0 ≤ x → 0 ≤ y →
    (∀ a b, 0 < x a → 0 < y b →
      x a = X a - d ∧ y b = Y b - d ∧ ((a, X a), (b, Y b)) ∈ U) →
    H x y

theorem splits [T2Space K] {X Y : Anchor K} {H : Anchor K → Anchor K → Prop}
    (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h : ∀ d > 0, ∀ z ∈ box X Y d, ∃ U ∈ 𝓝 z, Works X Y H d U) :
    Splits X Y H := by
  intro ε he
  obtain ⟨d,hX,hY,hd⟩ :=
    ((deficit hx he).and ((deficit hy he).and self_mem_nhdsWithin)).exists
  have hp (z : PairBox K) (hz : z ∈ box X Y d) :
      ∃ S T, S ×ˢ T ∈ 𝓝 z ∧ Pane {a | (a, X a) ∈ S} ∧ Pane {b | (b, Y b) ∈ T} ∧
        Works X Y H d (S ×ˢ T) := by
    obtain ⟨U,hu,hw⟩ := h d hd z hz
    obtain ⟨S,hS,T,hT,hU⟩ := mem_nhds_prod_iff.mp hu
    obtain ⟨_,hs,hsP,hsS⟩ := pane_basis X hS
    obtain ⟨_,ht,htP,htT⟩ := pane_basis Y hT
    refine ⟨_,_, prod_mem_nhds hs ht, hsP, htP, fun x y hx hy H ↦
      hw _ _ hx hy (fun a b ha hb ↦ ?_)⟩
    obtain ⟨ea,eb,ha',hb'⟩ := H a b ha hb
    exact ⟨ea,eb,hU ⟨hsS ha', htT hb'⟩⟩
  choose! S T hST hpS hpT hw using hp
  obtain ⟨u,hu,hcover⟩ := (compact_box X Y hd).elim_nhds_subcover _ hST
  obtain ⟨_,x,hx,hxp⟩ := segments hx hd hX _ (fun i : u ↦ hpS _ (hu _ i.2))
  obtain ⟨_,y,hy,hyp⟩ := segments hy hd hY _ (fun i : u ↦ hpT _ (hu _ i.2))
  refine ⟨_,_,_,_,hx,hy,fun i j ↦ ?_⟩
  obtain ⟨a,ha,ga⟩ := hxp i
  obtain ⟨b,hb,gb⟩ := hyp j
  obtain ⟨z,hz,haz,hbz⟩ := mem_iUnion₂.mp
    (hcover (subset_closure ⟨a,b,ha,hb,rfl⟩))
  refine hw _ (hu _ hz) _ _ (hx.nonneg _) (hy.nonneg _) (fun a b ha hb ↦ ?_)
  exact ⟨(ga _ ha).1, (gb _ hb).1, (ga _ ha).2 ⟨_,hz⟩ haz, (gb _ hb).2 ⟨_,hz⟩ hbz⟩

end Chart
end OAI.NumberTheory.Langlands.BlochKato.TP
