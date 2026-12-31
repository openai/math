module

public import OAI.NumberTheory.Langlands.BLine.Box
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A compact set of classical points with high capacity

Auxiliary to the harmonic-measure trap (P1, calculus:trap).

We put a binary tree in an open disk and take the closure of the set of all nodes.
Given finitely many strict vertices weighted by probabilities, some point in this
compact set can serve as a log pole with small total cost: the mean log distance
to the pole is nearly the would-be mean with pole at the boundary of the disk.

For the bound we still split by generations as in the effective resistance
argument, keeping an explicit score for each current open subdisk.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BLine

open Set Filter Real
open scoped Topology

variable {K : Type*} [NontriviallyNormedField K]

private def nodes (a : K) (s : ℕ → K) : ℕ → Set K
  | 0 => {a}
  | n+1 => nodes a s n ∪ (· + s n) '' nodes a s n

variable [IsUltrametricDist K]

private lemma approx_node (a : K) {s : ℕ → K} (hs : Antitone fun i => ‖s i‖)
    (n : ℕ) (x : K) (hx : x ∈ ⋃ i, nodes a s i) :
    ∃ y ∈ nodes a s n, dist x y ≤ ‖s n‖ := by
  rw [mem_iUnion] at hx
  obtain ⟨m, hx⟩ := hx
  rcases le_total m n with h | h
  · have : Monotone (nodes a s) := monotone_nat_of_le_succ <| by
      intro j
      rw [nodes]
      exact subset_union_left
    exact ⟨x, this h hx, by rw [dist_self]; exact norm_nonneg _⟩
  induction m, h using Nat.le_induction generalizing x with
  | base => exact ⟨x, hx, by rw [dist_self]; exact norm_nonneg _⟩
  | succ m h ih =>
    rw [nodes] at hx
    rcases hx with hx | ⟨z,hz,rfl⟩
    · exact ih x hx
    · obtain ⟨y, hy, hzy⟩ := ih z hz
      refine ⟨y, hy, (dist_triangle_max _ z _).trans (max_le ?_ hzy)⟩
      rw [dist_self_add_left]
      exact hs h

private lemma compact_nodes [CompleteSpace K] (a : K) {s : ℕ → K}
    (hs : Antitone fun i => ‖s i‖) (h : Tendsto (fun i => ‖s i‖) atTop (𝓝 0)) :
    IsCompact (closure <| ⋃ i, nodes a s i) := by
  have ht : TotallyBounded (⋃ i, nodes a s i) := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds hε)).exists
    have hf (i) : (nodes a s i).Finite := by
      induction i with
      | zero => rw [nodes]; exact finite_singleton _
      | succ i ih => rw [nodes]; exact ih.union (ih.image _)
    refine ⟨_, hf n, fun x hx => ?_⟩
    obtain ⟨y,hy,hxy⟩ := approx_node a hs n x hx
    exact mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball.mpr (hxy.trans_lt hn)⟩
  exact ht.closure.isCompact_of_isClosed isClosed_closure

-- Score assigned to a disk of radius r about c, for a vertex y:
-- log max (y c) r, with penalty ε in the open disk.
private def score (ε : ℝ) (y : BLine K) (r : ℝ) (c : K) : ℝ :=
  if r ≤ y c then log (y c) else log r - ε

omit [IsUltrametricDist K] in
private lemma score_children {ε r r' : ℝ} (hε : 0 ≤ ε) (hr' : 0 < r') (hr : r' < r)
    (h : log r ≤ log r' + ε/2) (y : BLine K) {a b : K} (hab : dist a b = r') :
    score ε y r a + score ε y r a ≤ score ε y r' a + score ε y r' b := by
  rcases le_or_gt r (y a) with ha | ha
  · have hb : y a ≤ y b := by
      have h' := y.le_max a b
      rw [dist_comm, hab] at h'
      exact (le_max_iff.mp h').resolve_right (not_le.mpr (hr.trans_le ha))
    rw [score, ite_eq_left ha, score, ite_eq_left (hr.trans_le ha).le,
      score, ite_eq_left ((hr.trans_le ha).le.trans hb)]
    exact add_le_add le_rfl (log_le_log (hr'.trans (hr.trans_le ha)) hb)
  rw [score, ite_eq_right (not_le.mpr ha)]
  have high (c) (hc : r' ≤ y c) : log r' ≤ score ε y r' c := by
    rw [score, ite_eq_left hc]
    exact log_le_log hr' hc
  have low (c) : log r' - ε ≤ score ε y r' c := by
    by_cases hc : r' ≤ y c
    · exact (sub_le_self _ hε).trans (high c hc)
    · rw [score, ite_eq_right hc]
  rcases le_max_iff.mp (hab.ge.trans (y.dist_le _ _)) with hy | hy
  · linarith only [h, high _ hy, low b]
  · linarith only [h, high _ hy, low a]

/-- A compact set inside an open disk with high capacity. -/
public theorem Disk.exists_capacity [CompleteSpace K] (d : Disk K) {ε : ℝ} (hε : 0 < ε)
    {t : K} (ht : exp (-(ε/2)) < ‖t‖) (ht' : ‖t‖ < 1) :
    ∃ C : Set K, IsCompact C ∧ (∀ z ∈ C, pt z ∈ d.opened) ∧
      ∀ (s : Finset (BLine K)) (_ : ∀ y ∈ s, ∃ e : Disk K, e.g = y)
        (w : BLine K → ℝ), (∀ y ∈ s, 0 ≤ w y) →
        ∃ a ∈ C, ∑ y ∈ s, w y * (log (max d.r (y d.c)) - ε) ≤ ∑ y ∈ s, w y * log (y a) := by
  have tp : 0 < ‖t‖ := (exp_pos _).trans ht
  obtain ⟨z,hz⟩ := d.strict
  let r (i : ℕ) := d.r * ‖t‖^i
  let u (i : ℕ) := z * t^(i+1)
  have rp (i) : 0 < r i := mul_pos d.pos (pow_pos tp _)
  have rn (i) : r (i+1) = r i * ‖t‖ := by simp only [r, pow_succ, mul_assoc]
  have rd (i) : r (i+1) < r i := by rw [rn]; exact mul_lt_of_lt_one_right (rp i) ht'
  have r0 : r 0 = d.r := by simp [r]
  have rt : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one tp.le ht').const_mul d.r
  have un (i) : ‖u i‖ = r (i+1) := by simp [r, u, hz]
  have ud : Antitone fun i => ‖u i‖ := antitone_nat_of_succ_le (by
    intro i
    rw [un,un]
    exact (rd _).le)
  have ut : Tendsto (fun i => ‖u i‖) atTop (𝓝 0) := by
    simp only [un]
    exact rt.comp (tendsto_add_atTop_nat _)
  refine ⟨_, compact_nodes d.c ud ut, ?_, ?_⟩
  · have h : (⋃ i, nodes d.c u i) ⊆ Metric.closedBall d.c (r 1) := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := approx_node d.c ud 0 x hx
      rw [nodes, mem_singleton_iff] at hy
      rw [hy,un] at hxy
      exact hxy
    exact fun x hx => (Metric.mem_closedBall.mp
      (closure_minimal h Metric.isClosed_closedBall hx)).trans_lt ((rd 0).trans_eq r0)
  intro s hs w hw
  let S i a := ∑ y ∈ s, w y * score ε y (r i) a
  have step (n) : ∃ a ∈ nodes d.c u n, S 0 d.c ≤ S n a := by
    induction n with
    | zero => exact ⟨d.c, by simp [nodes], le_rfl⟩
    | succ n ih =>
      obtain ⟨a, ha, h⟩ := ih
      have rh : log (r n) ≤ log (r (n+1)) + ε / 2 := by
        rw [rn, log_mul (rp _).ne' tp.ne']
        linarith only [(lt_log_iff_exp_lt tp).mpr ht]
      have hstep : S n a + S n a ≤ S (n+1) a + S (n+1) (a+u n) := by
        unfold S
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y hy => ?_
        rw [← mul_add, ← mul_add]
        exact mul_le_mul_of_nonneg_left (score_children hε.le (rp _) (rd _) rh y
          (by rw [dist_self_add_right, un])) (hw y hy)
      rw [nodes]
      rcases le_or_gt (S n a) (S (n+1) a) with h' | h'
      · exact ⟨a, Or.inl ha, h.trans h'⟩
      · exact ⟨_, Or.inr ⟨a,ha,rfl⟩, h.trans ((add_lt_add_iff_left _).mp
          ((add_lt_add_left h' (S n a)).trans_le hstep)).le⟩
  have h : ∀ᶠ n in atTop, ∀ y ∈ s, ∀ a, r n ≤ y a := s.eventually_all.mpr (by
    intro y hy
    obtain ⟨e,rfl⟩ := hs y hy
    filter_upwards [rt.eventually (gt_mem_nhds e.pos)] with n hn a
    exact (le_of_lt hn).trans (le_max_right _ _))
  obtain ⟨n, hn⟩ := h.exists
  obtain ⟨a, ha, hk⟩ := step n
  refine ⟨a, subset_closure (mem_iUnion.mpr ⟨n,ha⟩), le_trans ?_ (hk.trans ?_)⟩
  · refine Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (hw y hy)
    rcases le_or_gt d.r (y d.c) with hy' | hy'
    · rw [r0, score, ite_eq_left hy', max_eq_right hy']
      exact sub_le_self _ hε.le
    · rw [r0, score, ite_eq_right hy'.not_ge, max_eq_left hy'.le]
  · exact Finset.sum_le_sum fun y hy => by rw [score, ite_eq_left (hn y hy a)]

end OAI.NumberTheory.Langlands.BLine
