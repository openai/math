module

public import OAI.NumberTheory.Langlands.RankedSamples
public import OAI.NumberTheory.Langlands.ScoreComplete
public import OAI.NumberTheory.Langlands.BinStep

/-!
# Sample chains and limits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.Filter Topology MeasureTheory Set

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Score

variable (F : Score L)

theorem ker_level {s} (hs : UpperEvent s) : F.grid.cut s ∈ F.levelSet := by
  rcases hs.real_cases with rfl|rfl|⟨x,rfl⟩|⟨x,rfl⟩
  · simpa using F.bot_mem_levelSet
  · simpa using F.top_mem_levelSet
  · simpa using F.ge_mem_levelSet x
  · simpa using F.gt_mem_levelSet x

theorem level_ker {x} (hx : x ∈ F.levelSet) :
    ∃ s, UpperEvent s ∧ F.grid.cut s = x := by
  rcases hx with rfl|rfl|⟨t,rfl⟩|⟨t,rfl⟩
  · exact ⟨∅,.empty,by simp⟩
  · exact ⟨univ,.univ,by simp⟩
  · exact ⟨Ici t,.Ici _,by simp⟩
  · exact ⟨Ioi t,.Ioi _,by simp⟩

theorem map_level {φ} (hφ : Monotone φ) : (F.map φ hφ).levelSet ⊆ F.levelSet := by
  have r := F.realizes.map φ hφ
  rintro _ (rfl|rfl|⟨t,rfl⟩|⟨t,rfl⟩)
  · exact F.bot_mem_levelSet
  · exact F.top_mem_levelSet
  · rw [← r.cut_ge]; exact F.ker_level (r.event_ge _)
  · rw [← r.cut_gt]; exact F.ker_level (r.event_gt _)

theorem sup_level {x y} (hx : x ∈ F.levelSet) (hy : y ∈ F.levelSet) :
    x ⊔ y ∈ F.levelSet := by
  obtain ⟨s,hs,rfl⟩ := F.level_ker hx
  obtain ⟨t,ht,rfl⟩ := F.level_ker hy
  rw [← F.grid.cut_union hs ht]
  exact F.ker_level (hs.union ht)

end Score

variable [MetricSpace L] [RankMetric L] {u : ℕ → Score2 L} {X : Score2 L}

omit [CutOK L] [RankMetric L] in
private theorem diag_ge {x} (v : ℕ → ℝ)
    (hv : Tendsto (fun n => X.ge (v n)) atTop (𝓝 x))
    (hu : ∀ n, Tendsto (fun i => (u i).ge (v n)) atTop (𝓝 (X.ge (v n)))) :
    ∃ y : ℕ → L, Tendsto y atTop (𝓝 x) ∧ ∀ i, y i ∈ (u i).levelSet := by
  have ex i : ∃ z ∈ (u i).levelSet,
      dist x z < Metric.infDist x (u i).levelSet + 1 / (i+1 : ℝ) :=
    (Metric.infDist_lt_iff ⟨_,(u i).bot_mem_levelSet⟩).mp (lt_add_of_pos_right _ (by positivity))
  choose y hy hd using ex
  refine ⟨y,Metric.tendsto_nhds.mpr fun ε hε => ?_,hy⟩
  obtain ⟨n,hn⟩ := ((hv.dist tendsto_const_nhds).eventually
    (gt_mem_nhds (show dist x x < ε by simpa))).exists
  have p : dist x (X.ge (v n)) + 0 < ε := by rwa [dist_comm,add_zero]
  filter_upwards [((tendsto_const_nhds.dist (hu n)).add
    tendsto_one_div_add_atTop_nhds_zero_nat).eventually (gt_mem_nhds p)] with i hi
  rw [dist_comm]
  exact (hd i).trans (lt_of_le_of_lt
    (add_le_add (Metric.infDist_le_dist_of_mem ((u i).ge_mem_levelSet _)) le_rfl) hi)

theorem approx_level (h : Tendsto u atTop (𝓝 X)) {x} (hx : x ∈ X.levelSet) :
    ∃ y : ℕ → L, Tendsto y atTop (𝓝 x) ∧ (∀ i, y i ∈ (u i).levelSet) ∧
      (x = ⊥ ∨ x = ⊤ → ∀ i, y i = x) := by
  by_cases e : x = ⊥ ∨ x = ⊤
  · refine ⟨fun _ => x,tendsto_const_nhds,fun i => ?_,fun _ _ => rfl⟩
    rcases e with rfl|rfl
    · exact (u i).bot_mem_levelSet
    · exact (u i).top_mem_levelSet
  simp only [e,IsEmpty.forall_iff,and_true]
  have d := Measure.dense_of_ae (Score2.ae_tendsto_ge h)
  rcases hx with p|p|⟨t,rfl⟩|⟨t,rfl⟩
  · exact (e (.inl p)).elim
  · exact (e (.inr p)).elim
  · obtain ⟨v,_,m,l⟩ := d.exists_seq_strictMono_tendsto t
    exact diag_ge v ((X.tendsto_ge_left t).comp
      (tendsto_nhdsWithin_iff.mpr ⟨l,.of_forall fun i => (m i).1⟩)) fun i => (m i).2
  · obtain ⟨v,_,m,l⟩ := d.exists_seq_strictAnti_tendsto t
    exact diag_ge v ((X.tendsto_ge_right t).comp
      (tendsto_nhdsWithin_iff.mpr ⟨l,.of_forall fun i => (m i).1⟩)) fun i => (m i).2

open scoped RankMetric in
theorem FlagChain.approx_samples {n} (C : FlagChain L n)
    (h : Tendsto u atTop (𝓝 X)) (hc : C.Samples X) :
    ∃ B : ℕ → FlagChain L n, (∀ i, (B i).Samples (u i)) ∧
      ∀ k, Tendsto (fun i => (B i).cut k) atTop (𝓝 (C.cut k)) := by
  choose y l m e using fun k => approx_level h (hc.level k)
  let z (i) : Fin (n+1) → L :=
    Fin.induction (y 0 i) (fun j w => w ⊔ y j.succ i)
  have zero i : z i 0 = y 0 i := by simp [z]
  have succ i (j : Fin n) : z i j.succ = z i j.castSucc ⊔ y j.succ i := by simp [z]
  have le i k : y k i ≤ z i k := by
    cases k using Fin.cases with
    | zero => rw [zero]
    | succ j => rw [succ]; exact le_sup_right
  let B i : FlagChain L n := {
    cut := z i
    mono := Fin.monotone_iff_le_succ.mpr fun j => by rw [succ]; exact le_sup_left
    cut_zero := by rw [zero,e 0 (.inl C.cut_zero),C.cut_zero]
    cut_last := by
      apply top_unique
      simpa only [e _ (.inr C.cut_last),C.cut_last] using le i (Fin.last _)
  }
  refine ⟨B,fun i k => ?_,fun k => ?_⟩
  · change z i k ∈ (u i).levelSet
    induction k using Fin.induction with
    | zero => rw [zero]; exact m 0 i
    | succ j ih => rw [succ]; exact (u i).sup_level ih (m _ i)
  · change Tendsto (fun i => z i k) _ _
    induction k using Fin.induction with
    | zero => simpa only [zero] using l 0
    | succ j ih =>
      have r : C.cut j.castSucc ≤ C.cut j.succ := C.le j
      simpa only [sup_eq_right.mpr r,succ] using ih.sup_nhds (l j.succ)

omit [MetricSpace L] [RankMetric L]

theorem sample_bin (X : Score2 L) (k : ℕ) :
    ∃ (n : ℕ) (C : FlagChain L n) (s : Fin n → ℝ),
      StrictAnti s ∧ C.Samples X ∧ C.point s = X.binApprox k := by
  obtain ⟨n,C,s,_,hs,e,r⟩ := (X.finiteStep_binStep k).exists_point
  refine ⟨n,C,s,hs,fun i => ?_,Score2.ext (congrArg Score.ge e)⟩
  have m : C.cut i ∈ range (X.binStep k).ge := r ▸ mem_range_self _
  have l : (X.binStep k).levelSet ⊆ X.levelSet := X.map_level _
  exact l (.inr (.inr (.inl m)))

theorem samples_close (X : Score2 L) {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (C : FlagChain L n) (s : Fin n → ℝ),
      StrictAnti s ∧ C.Samples X ∧ dist (C.point s) X < ε := by
  obtain ⟨k,hk⟩ := (Metric.tendsto_nhds.mp X.tendsto_binApprox ε he).exists
  obtain ⟨n,C,s,a,b,e⟩ := sample_bin X k
  exact ⟨n,C,s,a,b,e.symm ▸ hk⟩

end OAI.NumberTheory.Langlands
