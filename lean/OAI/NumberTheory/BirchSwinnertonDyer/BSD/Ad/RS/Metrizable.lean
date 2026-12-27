module
public import OAI.NumberTheory.BirchSwinnertonDyer.Lip

/-! # Existence of good metrics

Embed a compact separated surface using finitely many charts padded with bump functions.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set Filter Topology Metric

variable {X : Type} [TopologicalSpace X] [Surface X] [T2Space X]

namespace Embedding


lemma exists_bump (x : X) : ∃ (c : Chart X) (f : X → ℝ × ℂ) (s : Set X),
    (∀ y, NiceAt f y) ∧ IsOpen s ∧ x ∈ s ∧ s ⊆ c.target ∧
    (∀ y ∈ s, (f y).2 = c.symm y) ∧
    (∀ y ∈ s, ∀ z, f y = f z → y = z) := by
  classical
  obtain ⟨c,hc,rfl,_⟩ := exists_chart_ball x 2 univ_mem
  let b := fun w : ℂ ↦ min 1 (max 0 (2 - ‖w‖))
  have hb : ∀ w, LipAt b w := fun _ ↦ ((LipschitzWith.const 1).min
    ((LipschitzWith.const 0).max ((LipschitzWith.const 2).sub lipschitzWith_one_norm))).lipAt
  let g := fun w ↦ (b w, b w • w)
  have hg : ∀ w, LipAt g w := fun w ↦ (hb w).prodMk ((hb w).smul lipAt_id)
  let f := fun y : X ↦ if y ∈ c.target then g (c.symm y) else 0
  let s := c '' ball 0 1
  have hc' : ball 0 1 ⊆ c.source := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by norm_num))).trans hc
  have hs : s ⊆ c.target := image_subset_iff.mpr fun _ hw ↦ c.map_source (hc' hw)
  have hf : ∀ y ∈ s, f y = (1, c.symm y) := by
    rintro _ ⟨w,hw,rfl⟩
    have hb' : b w = 1 := min_eq_left (le_max_of_le_right (by linarith [mem_ball_zero_iff.mp hw]))
    simp [f,g,hc' hw,hb']

  refine ⟨c,f,s,?_, c.isOpen_image isOpen_ball hc', mem_image_of_mem _ (by simp), hs,
    fun y hy ↦ by rw [hf y hy], ?_⟩
  · intro y
    by_cases hy : y ∈ c.target
    · refine ((hg _).comp_nice (c.symm.holAt hy).niceAt).congr ?_
      filter_upwards [c.target_mem_nhds hy] with z hz using (_root_.ite_eq_left hz).symm
    · have hcl := ((isCompact_closedBall ..).image_of_continuousOn
        (c.continuousOn.mono hc)).isClosed
      have hn : y ∉ c '' closedBall 0 2 := by
        rintro ⟨w,hw,rfl⟩
        exact hy (c.map_source (hc hw))
      refine (niceAt_const (y:=0)).congr ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds hn] with z hz
      by_cases hm : z ∈ c.target
      · have h : 2 < ‖c.symm z‖ := lt_of_not_ge fun h ↦ hz
          ⟨_,mem_closedBall_zero_iff.mpr h, c.right_inv hm⟩
        have hb' : b (c.symm z) = 0 := by simp [b,h.le]
        simp [f,hm,g,hb']; rfl
      · exact (_root_.ite_eq_right hm).symm
  · intro y hy z he
    rw [hf y hy] at he
    by_cases hz : z ∈ c.target
    · simp only [f,hz,↓reduceIte,g,Prod.mk.injEq] at he
      exact c.symm.injOn (hs hy) hz (by simpa [← he.1] using he.2)
    · exact absurd (congrArg Prod.fst he) (by simp [f,hz])


structure Model (X : Type) [TopologicalSpace X] [Surface X] where
  M : Type
  [metric : MetricSpace M]
  emb : X → M
  embedding : IsEmbedding emb
  nice (x : X) : NiceAt emb x
  control (x : X) : ∃ c : Chart X, x ∈ c.target ∧ ∃ s ∈ 𝓝 x, ∀ y ∈ s, ∀ z ∈ s,
    dist (c.symm y) (c.symm z) ≤ dist (emb y) (emb z)

attribute [instance] Model.metric

lemma model [CompactSpace X] : Nonempty (Model X) := by
  choose c f s hf hopen hx hs he hi using exists_bump (X:=X)
  obtain ⟨t,_,ht⟩ := isCompact_univ.elim_nhds_subcover s fun x _ ↦
    (hopen x).mem_nhds (hx x)
  have ht' (x : X) : ∃ i : t, x ∈ s i := by
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact ⟨⟨i,hi⟩,hx⟩
  let g := fun (x : X) (i : t) ↦ f i x
  have hg : ∀ x, NiceAt g x := fun x ↦ niceAt_pi.mpr fun i ↦ hf i x
  have hi' : Function.Injective g := by
    intro y z h
    obtain ⟨i,hy⟩ := ht' y
    exact hi i y hy z (congrFun h i)
  refine ⟨⟨_, g, ((continuous_of_nice hg).isClosedEmbedding hi').isEmbedding, hg, ?_⟩⟩
  intro x
  obtain ⟨i,hx⟩ := ht' x
  refine ⟨c i, hs i hx, s i, (hopen i).mem_nhds hx, ?_⟩
  intro y hy z hz
  rw [← he i y hy, ← he i z hz]
  refine le_trans (show _ ≤ dist (g y i) (g z i) from le_max_right _ _) ?_
  exact (dist_pi_le_iff dist_nonneg).mp le_rfl i

omit [T2Space X] in
lemma Model.good (m : Model X) :
    letI := m.embedding.comapMetricSpace m.emb
    GoodMetric X := by
  let := m.embedding.comapMetricSpace m.emb
  apply goodMetric_of_cover
  intro x
  obtain ⟨c,hx,s,hs,h⟩ := m.control x
  refine ⟨c,hx,⟨1,s,hs,LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩,?_⟩
  · rw [NNReal.coe_one,one_mul]
    exact h y hy z hz
  · obtain ⟨K,t,ht,h⟩ := m.nice x c hx
    exact ⟨K,t,ht,h⟩

end Embedding

variable [CompactSpace X]

/-- A compatible metric. Topology agrees definitionally. -/
@[instance_reducible] def Surface.metric (X : Type) [TopologicalSpace X] [Surface X]
    [T2Space X] [CompactSpace X] : MetricSpace X :=
  let m : Embedding.Model X := Embedding.model.some
  m.embedding.comapMetricSpace m.emb

lemma Surface.goodMetric_metric : letI := Surface.metric X; GoodMetric X :=
  (Embedding.model (X:=X)).some.good

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
