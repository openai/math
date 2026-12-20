module
public import OAI.NumberTheory.BSD.RADCOM.C10.Sweep.Service
import OAI.NumberTheory.BSD.RADCOM.HMat.Schur
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C10

namespace Sweep
open C09 Filter
open scoped Quaternion Topology Classical

variable {G : QGroup} {a : ℕ} (S : Sky G a) [S.MatrixLaw]

abbrev Interval := Set.Icc (0 : ℝ) 1

lemma eventually_forall_compact {α β : Type} (f : β → α) (s : β → Interval)
    {u : Filter α} {p : β → Prop}
    (h : ∀ (v : Filter β) (z : Interval), Tendsto f v u → Tendsto s v (𝓝 z) →
      ∀ᶠ b in v, p b) :
    ∀ᶠ a in u, ∀ b, f b = a → p b := by
  have : {b | p b} ∈ comap f u := by
    apply mem_iff_ultrafilter.mpr
    intro v hv
    exact h v _ (tendsto_comap.mono_left hv) (v.map s).le_nhds_lim
  exact mem_comap'.mp this

variable {K : Type} {r c : ℝ}

lemma continuous_path (c : ℝ) : Continuous (fun s : Interval => path c s) := by
  unfold path; fun_prop

lemma continuous_rate (hc : 0 < c) : Continuous (fun s : Interval => rate c s) :=
  continuous_const.div (continuous_path c) fun s => (path_pos hc s.2).ne'

lemma continuous_test (hr : 0 < r) (hc : 0 < c) (b : QCol K) (C : HMat K) :
    Continuous (fun s : Interval => test r c b C s) := by
  have hp := continuous_path c
  have hg : ∀ s : Interval, path c s ≠ 0 := fun s => (path_pos hc s.2).ne'
  have hr' := continuous_rate hr
  have hc' := continuous_rate hc
  unfold test
  fun_prop

/-- Zero-background centered volume. -/
abbrev center : Vol := fun D => S.center 0 D

variable [Fintype K]

lemma le_bill (hr : 0 < r) (hc : 0 < c) (b : QCol K) (C : HMat K) (s : Interval) :
    path c s ^ a * S.center 0 (test r c b C s) ≤ bill (center S) a r c b C := by
  have h := ((continuous_path c).pow a).mul
    ((S.continuous_center 0).comp (continuous_test hr hc b C))
  exact le_ciSup (isCompact_range h).bddAbove s

lemma bill_nonneg (hr : 0 < r) (hc : 0 < c) (b : QCol K) (C : HMat K) :
    0 ≤ bill (center S) a r c b C :=
  (mul_nonneg (pow_nonneg (path_pos hc (0 : Interval).prop).le _) (S.center_nonneg _ _)).trans
    (le_bill S hr hc b C 0)

lemma bill_zero (hc : 0 < c) (hr : c ≤ r) (b : QCol K) (C : HMat K) :
    bill (center S) a r c b C = 0 := by
  refine le_antisymm (ciSup_le fun s => ?_) (bill_nonneg S (hc.trans_le hr) hc b C)
  dsimp only [center]
  rw [S.center_eq_zero _ (i := Sum.inr ()), mul_zero]
  unfold widths
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  simpa [test, HMat.aug, HMat.diagonal, QMat.one_apply] using sub_nonpos_of_le (rate_mono hc hr s.2)

/-- Sherman-Morrison calculation underlying the bill bound after eliminating K. -/
private lemma test_pivot {C : HMat K} {b : QCol K} {p : ℝ} (s : Interval)
    (hc : 0 < c) (hp : 0 < p) (hC : C.PosDef)
    (h : C.schur b (HMat.scalar c) = .scalar p)
    (hU : (C - (s.val / path c s) • b.cov).PosDef) :
    (C - (s.val / path c s) • b.cov).schur ((path c s)⁻¹ • b)
        (.scalar (rate c s - rate r s)) = .scalar (rate p s - rate r s) := by
  have h₀ := HMat.mat_schur_eq_add C b (.scalar c)
  rw [h] at h₀
  have hz := path_pos hc s.2
  have hw := path_pos hp s.2
  dsimp only [rate, path] at *
  rw [HMat.eq_iff_mat, HMat.schur_eq_of_correction hU.isUnit
    ((1 + s.val * (p-1))⁻¹ • C.correction b)]
  · hmat [h₀, hz, hw]
  · hmat [h₀, hz, hw, HMat.mul_correction hC.isUnit b]

private lemma spreadVol_test_zero {C : HMat K} {b : QCol K} {p : ℝ} (s : Interval)
    (hc : 0 < c) (hp : 0 < p) (hC : C.PosDef)
    (h : C.schur b (HMat.scalar c) = .scalar p) (hr : p ≤ r) :
    S.spreadVol 0 (test r c b C s) = 0 := by
  by_cases hU : (C - (s.val / path c s) • b.cov).PosDef
  · rw [test, HMat.aug, S.spreadVol_block, test_pivot s hc hp hC h hU,
      S.center_eq_zero _ (i := ()), mul_zero]
    unfold widths
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    simpa [HMat.diagonal, QMat.one_apply] using sub_nonpos_of_le (rate_mono hp hr s.2)
  · apply S.spreadVol_of_not_posDef
    simpa [test, HMat.aug]

lemma sprMap_eq (n : ℕ) :
    sprMap (Prod.fst : K × Fin n → K) = repMat K n := by
  simp [sprMap_fst, repMat]

lemma repDiag_eq (n : ℕ) (D : HMat K) :
    repDiag a n D = sprBlock a Prod.fst D := by
  rw [repDiag, sprBlock, sprMap_eq]

private lemma test_rep (n : ℕ) (b : QCol K) (C : HMat K) (s : ℝ) :
    test r c (repMat K n * b) (repDiag a n C) s = expand a n (test r c b C s) := by
  simp only [expand, expandMat, sprBlock, sprMap_eq, test, HMat.aug,
    HMat.ul_block, HMat.ur_block, HMat.lr_block, repDiag]
  hmat

/-- Convergence after uniform expansion (zero background). -/
lemma tendsto_center_expand {J α : Type} [Finite J]
    {D : HMat (J ⊕ K)} {u : Filter α} {n : α → ℕ} (hn : Tendsto n u atTop)
    {D' : α → HMat (J ⊕ K)} (hD : Tendsto D' u (𝓝 D)) :
    Tendsto (fun t => S.center 0 (expand a (n t) (D' t))) u (𝓝 (S.spreadVol 0 D)) := by
  simpa [expand] using S.tendsto_center_expand_fst 0 hD hn

private lemma bill_rep_aux {C : HMat K} {b : QCol K} {p : ℝ}
    (hc : 0 < c) (hp : 0 < p) (hC : C.PosDef)
    (h : C.schur b (HMat.scalar c) = .scalar p) (hr : p ≤ r) :
    Tendsto (fun n => bill (center S) a r c (repMat K n * b) (repDiag a n C)) atTop (𝓝 0) := by
  have hr' := hp.trans_le hr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  let term (x : ℕ × Interval) := path c x.2 ^ a *
    S.center 0 (expand a x.1 (test r c b C x.2))
  have ht : ∀ᶠ n in atTop, ∀ x : ℕ × Interval, x.1 = n → term x ≤ δ := by
    apply eventually_forall_compact Prod.fst Prod.snd
    intro v s hn hs
    have ht := (((continuous_path c).pow a).continuousAt.tendsto.comp hs).mul
      (tendsto_center_expand S hn ((continuous_test hr' hc b C).continuousAt.tendsto.comp hs))
    rw [spreadVol_test_zero S s hc hp hC h hr, mul_zero] at ht
    exact ht.eventually (ge_mem_nhds hδ)
  filter_upwards [ht] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (bill_nonneg S hr' hc _ _)]
  refine lt_of_le_of_lt (ciSup_le fun s => ?_) hδε
  rw [test_rep]
  exact hn (n, s) rfl

lemma bill_rep {J : Type} [Fintype J]
    {A : HMat J} {X : QMat J K} {C : HMat K} (h : (A.block X C).PosDef)
    (q : J) (hd : (C.schur X.adj A).diagonal q ≤ r) :
    Tendsto (fun n => bill (center S) a r (A.diagonal q)
      (repMat K n * X.adj * QMat.unitCol q)
      (repDiag a n C)) atTop (𝓝 0) := by
  have h' : (C.block X.adj A).PosDef := by
    rw [show C.block X.adj A = (A.block X C).select (Equiv.sumComm K J) by hmat]
    exact h.select (Equiv.sumComm K J).injective
  have ⟨hC, hS⟩ := HMat.posDef_block_iff.mp h'
  have ⟨hA, _⟩ := HMat.posDef_block_iff.mp h
  simp only [QMat.mul_assoc]
  refine bill_rep_aux S (hA.diagonal_pos q) (hS.diagonal_pos q) hC ?_ hd
  rw [← HMat.quad_unitCol A, ← HMat.pull_col, HMat.schur_pull, HMat.pull_col,
    HMat.quad_unitCol]

lemma center_select {L : Type} [Finite L] (D : HMat K) (f : L ≃ K) :
    S.center 0 (D.select f) = S.center 0 D :=
  S.center_reindex 0 D f

lemma volume_rep {D : HMat K} (h : D.PosDef) :
    Tendsto (fun n => S.center 0 (repDiag a n D)) atTop (𝓝 (D.det ^ a)) := by
  have ht := tendsto_center_expand S (n := fun n => n) tendsto_id
    (tendsto_const_nhds (x := D.block 0 (0 : HMat Empty)))
  rw [S.spreadVol_all_spread, HMat.ul_block, HMat.detP, ite_eq_left h] at ht
  refine ht.congr (fun n => ?_)
  rw [← center_select S _ (Equiv.sumEmpty _ _).symm]
  rw [repDiag_eq]
  congr 1
  ext x y : 2
  rw [HMat.select_apply]
  change (sprBlock a Prod.fst (D.block 0 (0 : HMat Empty)).ul) x y = _
  rw [HMat.ul_block]

end Sweep
end OAI.NumberTheory.BSD.RADCOM.C10
