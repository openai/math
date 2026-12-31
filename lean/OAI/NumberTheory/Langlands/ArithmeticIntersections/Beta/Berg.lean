module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Freeze
import OAI.NumberTheory.Langlands.BLine.PSHBasic
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.MarkLimits
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Infinite join with harmonic value

We are given frozen data linked to trunk markings. The join (of
the frozen data) has harmonic valuation; moreover, up to any
positive shift the indices have a finite upper net. Then the join
is again linked to a trunk marking.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open BLine Filter Topology Jensen

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {b : Box K} {c : K} {h : pt c ∈ b.trunk}
  {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}

variable [IsAlgClosed K] [CompleteSpace K]

private lemma max_zero {x : Places b → ℝ} {y : K → ℝ}
    (l : (placeStage h).Link x y)
    (hy : WPSHOn b.trunk y)
    (hx : ∀ i, x i = 0)
    {z} (hz : pt z ∈ b.trunk) : y z = 0 := by
  have bd (v) (hv : v ∈ b.bd) a (ha : 0 < a) : ∀ᶠ z in v.cn, pt z ∈ b.trunk → y z ≤ a := by
    have tl := l.near v hv
    rw [place_germ _ _ _ hv, hx] at tl
    have t : Tendsto y _ (𝓝 0) := tendsto_iff_dist_tendsto_zero.mpr (by simpa [dist_comm] using tl)
    exact eventually_inf_principal.mp (t.eventually (ge_mem_nhds ha))
  have nonpos (v) (hv : v ∈ b.trunk) : extend y v ≤ 0 := by
    rw [← extend_const (x := v) 0]
    apply (hy v hv).boundedAt.extend_mono (wpshAt_const 0).boundedAt
    filter_upwards [v.tendsto_pt_cn.eventually (b.isOpen_trunk.mem_nhds hv)] with a ha
    simpa using Box.trunk_compare hy (c := fun _ => 0) bd ha
  have e : extend y (pt c) = 0 := (hy _ h).extend_pt.trans (l.center.symm.trans (hx _))
  have good : IsOpen {v ∈ b.trunk | extend y v = 0} := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro v ⟨hv,ev⟩
    have m := b.isOpen_trunk.mem_nhds hv
    have g := (hy v hv).strong_max (by
      filter_upwards [m] with t ht using (nonpos t ht).trans_eq ev.symm)
    filter_upwards [m,g] with t ht et using ⟨ht, et.trans ev⟩
  have bad : IsOpen {v ∈ b.trunk | extend y v < 0} := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro v ⟨hv,ev⟩
    exact inter_mem (b.isOpen_trunk.mem_nhds hv) ((hy v hv).upper 0 ev)
  rw [← (hy _ hz).extend_pt]
  refine (b.isPreconnected_trunk.subset_left_of_subset_union good bad
    (Set.disjoint_left.mpr (fun _ g n => n.2.ne g.2))
    ?_ ⟨_, h, h, e⟩ hz).2
  intro v hv
  rcases (nonpos v hv).eq_or_lt with k|k
  · exact .inl ⟨hv,k⟩
  · exact .inr ⟨hv,k⟩

private lemma promote {x : Places b → ℝ} {y : K → ℝ}
    (l : (placeStage h).Link x y) (hy : WPSHOn b.trunk y)
    (hs : x ∈ (placeTest h).h) : HarmOn b.trunk y := by
  obtain ⟨f,hf,lf⟩ := Stage.Shifts.solve hs
  apply hf.congr
  intro v hv
  filter_upwards [v.tendsto_pt_cn.eventually (b.isOpen_trunk.mem_nhds hv)] with z hz
  have k := max_zero ((l.pair lf).map (uniformContinuous_fst.add uniformContinuous_snd.neg))
    (hy.add hf.neg.wpshOn) (fun _ => add_neg_cancel _) hz
  exact (sub_eq_zero.mp k).symm

section
omit [IsAlgClosed K] [CompleteSpace K] in
private lemma uniform_link {X : Type*} [MetricSpace X] {x : Places b → X} {y : K → X}
    (ha : ∀ ε : ℝ, 0 < ε → ∃ u v, (placeStage h).Link u v ∧
      (∀ i, dist (x i) (u i) ≤ ε) ∧ ∀ z, pt z ∈ b.trunk → dist (y z) (v z) ≤ ε) :
    (placeStage h).Link x y where
  center := by
    apply dist_le_zero.mp
    refine le_of_forall_pos_le_add fun ε he => ?_
    obtain ⟨u,v,l,hx,hy⟩ := ha _ (half_pos he)
    rw [zero_add, ← add_halves ε]
    refine (dist_triangle _ _ _).trans (add_le_add (hx _) ?_)
    rw [l.center, dist_comm]
    exact hy _ h
  near w hw := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨u,v,l,hx,hy⟩ := ha _ (show 0 < ε/3 by positivity)
    filter_upwards [(l.near w hw).eventually (gt_mem_nhds (show 0 < ε/3 by positivity)),
      mem_inf_of_right (mem_principal_self _)] with z k hz
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, ← add_thirds ε]
    exact ((dist_triangle _ _ _).trans
      (add_le_add_left (dist_triangle _ _ _) _)).trans_lt
      (add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt (hx _) k)
        ((dist_comm ..).trans_le (hy _ hz)))
end

open BTMetric
variable {A : Row C} {ι : Type*}

private lemma cap {s : Finset ι} (hs : s.Nonempty) {μ : ι → S A}
    {ε : ℝ} (net : ∀ i, ∃ j ∈ s, μ i ≤ shift (μ j) ε) :
    shift (s.sup' hs μ) ε ∈ upperBounds (Set.range μ) := by
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,hj,k⟩ := net i
  exact k.trans (shift_mono (Finset.le_sup' μ hj) le_rfl)

private lemma mesh {s : Finset ι} (hs : s.Nonempty) {μ : ι → S A} {ε : ℝ} (he : 0 < ε)
    (net : ∀ i, ∃ j ∈ s, μ i ≤ shift (μ j) ε)
    {x} (hx : IsLUB (Set.range μ) x) :
    dist x (s.sup' hs μ) ≤ ε := by
  have lo : s.sup' hs μ ≤ x := Finset.sup'_le _ _ (fun i _ => hx.1 ⟨i,rfl⟩)
  have hi := hx.2 (cap hs net)
  refine (dist_le_of_mem_Icc ⟨lo,hi⟩ ⟨le_rfl,lo.trans hi⟩).trans_eq ?_
  rw [dist_comm, dist_shift_self, abs_of_pos he, S.mass, Real.sqrt_one, one_mul]

variable [Nonempty ι] [Rack.NatTransferWorks.{0,0}] {g : Rack.Gens S K}

/-- Join with harmonic valuation and a finite upper net at each precision. -/
theorem Berg.lub (on : On S b.trunk g)
    {x : ι → Places b → S A}
    (ice : ∀ i, Berg h g (x i))
    (net : ∀ ε : ℝ, 0 < ε → ∃ s : Finset ι, ∀ i, ∃ j ∈ s, ∀ k, x i k ≤ shift (x j k) ε)
    {X : Places b → S A} (hx : ∀ k, IsLUB (Set.range (fun i => x i k)) (X k))
    (val : (fun k => rk (X k)) ∈ (placeTest h).h) :
    Berg h g X := by
  choose y hy l using ice
  have carry {ε : ℝ} {s : Finset ι} (n : ∀ i, ∃ j ∈ s, ∀ k, x i k ≤ shift (x j k) ε)
      {z} (hz : pt z ∈ b.trunk) (i) : ∃ j ∈ s, y i z ≤ shift (y j z) ε := by
    obtain ⟨j,hj,r⟩ := n i
    refine ⟨j,hj,gap_eq_zero.mp ?_⟩
    have lip : UniformContinuous (fun p : S A × S A => gap p.1 p.2) :=
      (BTMetric.lipschitz_rk.uniformContinuous.comp uniformContinuous_fst).sub
        (BTMetric.lipschitz_rk.uniformContinuous.comp BTMetric.lipschitz_inf.uniformContinuous)
    exact max_zero (((l i).pair ((l j).map (isometry_shift ε).uniformContinuous)).map lip)
      (((hy i).signed _).gap (((hy j).shift (harmOn_const ε)).signed _) b.isOpen_trunk on)
      (fun k => gap_eq_zero.mpr (r k)) hz
  have : RankCC (S A) := rankCC _
  have Yex (z : K) : ∃ Y, pt z ∈ b.trunk → IsLUB (Set.range (fun i => y i z)) Y := by
    obtain ⟨s,hs⟩ := net _ one_pos
    obtain ⟨j,hj,_⟩ := hs (Classical.arbitrary _)
    by_cases hz : pt z ∈ b.trunk
    · obtain ⟨Y,hY⟩ := Ranked.exists_isLUB _ (Set.range_nonempty _) ⟨_,cap ⟨j,hj⟩ (carry hs hz)⟩
      exact ⟨Y,fun _ => hY⟩
    · exact ⟨0,fun v => (hz v).elim⟩
  choose Y hY using Yex
  have join {s : Finset ι} (hs : s.Nonempty) :
      (placeStage h).Link (fun k => s.sup' hs (x · k)) (fun z => s.sup' hs (y · z)) ∧
      SignedOn S b.trunk g .pos (fun z => s.sup' hs (y · z)) := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i =>
      simp only [Finset.sup'_singleton]
      exact ⟨l i, (hy i).signed _⟩
    | cons i _ _ hs ih =>
      simp only [Finset.sup'_cons hs]
      exact ⟨((l i).pair ih.1).map BTMetric.lipschitz_sup.uniformContinuous, ((hy i).signed _).sup ih.2⟩
  have link : (placeStage h).Link X Y := by
    refine uniform_link (fun ε he => ?_)
    obtain ⟨s,hs⟩ := net _ he
    obtain ⟨j,hj,_⟩ := hs (Classical.arbitrary _)
    refine ⟨_,_,(join ⟨j,hj⟩).1,
      fun k => mesh _ he (fun i => ?_) (hx k),
      fun z hz => mesh _ he (carry hs hz) (hY z hz)⟩
    obtain ⟨j',hj',r⟩ := hs i
    exact ⟨j',hj',r k⟩
  have pos : SignedOn S b.trunk g .pos Y := by
    refine .of_approx b.isOpen_trunk (fun _ sub _ he => ?_)
    obtain ⟨s,hs⟩ := net _ he
    obtain ⟨j,hj,_⟩ := hs (Classical.arbitrary _)
    exact ⟨_,(join ⟨j,hj⟩).2.mono sub,
      fun z hz => mesh _ he (carry hs (sub hz)) (hY z (sub hz))⟩
  exact ⟨Y,pos.markOn (promote (link.map BTMetric.lipschitz_rk.uniformContinuous)
    (pos.rank b.isOpen_trunk on) val),link⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
