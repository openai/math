module

public import OAI.ArithmeticGeometry.Langlands.Depth

/-!
# Completeness via depths
-/

public section
namespace OAI.ArithmeticGeometry.Langlands
open Filter Topology

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [SeminormedAddCommGroup R] [IsUltrametricDist R]

variable (p) in
lemma exists_pRad_lt {ε : ℝ} (hε : 0 < ε) : ∃ s, pRad p s < ε := by
  obtain ⟨δ,hδ,hδε⟩ := exists_between hε
  obtain ⟨s,rfl⟩ := exists_pRad_eq p hδ
  exact ⟨s,hδε⟩

omit [IsUltrametricDist R] in
lemma complete_deep [CompleteSpace R] (x : ℝ → R)
    (hx : ∀ {s t}, s ≤ t → Deep p (x t - x s) s) :
    ∃ y, ∀ s, Deep p (y - x s) s := by
  have : CauchySeq x := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨s,hs⟩ := exists_pRad_lt p hε
    exact ⟨s, fun t ht => by rw [dist_eq_norm]; exact (hx ht).norm_le.trans_lt hs⟩
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete this
  refine ⟨y, fun s => le_of_tendsto (hy.sub_const (x s)).norm ?_⟩
  filter_upwards [eventually_ge_atTop s] with t ht using hx ht

variable (p) in
lemma complete_of_deep (h : ∀ x : ℝ → R,
    (∀ {s t}, s ≤ t → Deep p (x t - x s) s) → ∃ y, ∀ s, Deep p (y - x s) s) :
    CompleteSpace R := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro x hx
  have h' (s : ℝ) : ∃ n, ∀ m ≥ n, Deep p (x m - x n) s := by
    obtain ⟨n,hn⟩ := Metric.cauchySeq_iff'.mp hx _ (pRad_pos p s)
    exact ⟨n, fun m hm => by rw [Deep, ← dist_eq_norm]; exact (hn m hm).le⟩
  choose n hn using h'
  obtain ⟨y,hy⟩ := h (fun s => x (n s)) (by
    intro s t hst
    rcases le_total (n s) (n t) with hnt|hnt
    · exact hn s _ hnt
    · exact (hn t _ hnt).symm.mono hst)
  refine ⟨y, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨s,hs⟩ := exists_pRad_lt p hε
  refine ⟨n s, fun m hm => ?_⟩
  rw [dist_eq_norm]
  exact ((hn s m hm).trans (hy s).symm).norm_le.trans_lt hs

end OAI.ArithmeticGeometry.Langlands
