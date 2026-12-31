module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Volumetric packing

A bound on packing numbers in finite-dimensional normed spaces
(by volume), and corresponding net.
-/

namespace OAI.Analysis

public section

open Module

namespace MetricEntropy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open _root_.MeasureTheory Metric Set in
theorem ball_packing {ι : Type*} [Finite ι] {R r : ℝ} (x : ι → E) (hR : 0 < R) (hr : 0 < r)
    (fit : ∀ i, r + ‖x i‖ ≤ R) (sep : Pairwise fun i j => r + r ≤ dist (x i) (x j)) :
    (Nat.card ι : ℝ) ≤ (R / r) ^ finrank ℝ E := by
  let := Fintype.ofFinite ι
  borelize E
  let μ : Measure E := Measure.addHaar
  have hd : Pairwise (Function.onFun Disjoint (fun i => ball (x i) r)) :=
    fun _ _ h => ball_disjoint_ball (sep h)
  have hs : (⋃ i, ball (x i) r) ⊆ ball 0 (R / r * r) := by
    rw [div_mul_cancel₀ _ hr.ne']
    exact iUnion_subset fun i => ball_subset_ball' (by simpa using fit i)
  have h := measure_mono (μ := μ) hs
  rw [measure_iUnion hd (fun _ => measurableSet_ball),
    tsum_fintype,
    Finset.sum_congr rfl (fun _ _ => μ.addHaar_ball_center _ _),
    Finset.sum_const, nsmul_eq_mul, μ.addHaar_ball_mul_of_pos _ (by positivity),
    ENNReal.mul_le_mul_iff_left (measure_ball_pos μ _ hr).ne' measure_ball_lt_top.ne,
    ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  simpa [Nat.card_eq_fintype_card] using h

/-- A maximal packing doubles as a net. -/
theorem exists_norm_net {R ε : ℝ} (K : Set E) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ s : Finset E, (s.card : ℝ) ≤ (1 + 2 * R / ε) ^ finrank ℝ E ∧
      (↑s : Set E) ⊆ K ∧ ∀ x ∈ K, ‖x‖ ≤ R → ∃ y ∈ s, ‖x - y‖ ≤ ε := by
  classical
  let S := {s : Finset E | (∀ x ∈ s, x ∈ K ∧ ‖x‖ ≤ R) ∧
    (s : Set E).Pairwise fun x y => ε < dist x y}
  have bound {s : Finset E} (hs : s ∈ S) :
      (s.card : ℝ) ≤ (1 + 2 * R / ε) ^ finrank ℝ E := by
    have e : (ε / 2 + R) / (ε / 2) = 1 + 2 * R / ε := by
      rw [add_div, div_self (half_pos hε).ne', div_div_eq_mul_div, mul_comm]
    rw [← e, show s.card = Nat.card s by simp]
    refine ball_packing (fun x : s => x.val) (by positivity) (half_pos hε)
      (fun x => add_le_add le_rfl (hs.1 x x.property).2) ?_
    exact fun x y h => (add_halves ε).trans_le
      (hs.2 x.property y.property (fun he => h (Subtype.ext he))).le
  have fin : (Finset.card '' S).Finite :=
    (Set.finite_le_nat _).subset (Set.image_subset_iff.mpr fun _ hs => Nat.le_floor (bound hs))
  obtain ⟨s, hs⟩ := fin.exists_maximalFor' Finset.card S ⟨∅, by simp [S]⟩
  refine ⟨s, bound hs.1, fun _ h => (hs.1.1 _ h).1, fun x hk hx => ?_⟩
  simp only [← dist_eq_norm]
  by_contra! h
  have hx' : x ∉ s := fun he => (h x he).not_ge ((dist_self x).trans_le hε.le)
  refine hs.not_gt (j := insert x s)
    ⟨(Finset.forall_mem_insert _ _ _).mpr ⟨⟨hk, hx⟩, hs.1.1⟩, ?_⟩
    (by rw [Finset.card_insert_of_notMem hx']; exact Nat.lt_succ_self _)
  rw [Finset.coe_insert, Set.pairwise_insert]
  exact ⟨hs.1.2, fun y hy _ => ⟨h y hy, (h y hy).trans_eq (dist_comm ..)⟩⟩

end MetricEntropy

end

end OAI.Analysis
