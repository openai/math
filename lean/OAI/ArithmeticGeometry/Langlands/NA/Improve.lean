module

public import OAI.ArithmeticGeometry.Langlands.NA.Ultra
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Iteration of strict improvements
-/

public section

open Filter Topology

namespace OAI.ArithmeticGeometry.Langlands.NA

/-- Geometric improvement with distance control. -/
lemma exists_exact {E : Type*} [PseudoMetricSpace E] [IsUltrametricDist E] [CompleteSpace E]
    {f : E → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {r C : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
    (h : ∀ x, ∃ y, dist y x ≤ C * f x ∧ f y ≤ r * f x)
    (a : E) :
    ∃ b, dist b a ≤ C * f a ∧ f b = 0 := by
  choose g hg hg' using h
  let u (n : ℕ) := g^[n] a
  have hu (n) : u (n + 1) = g (u n) := Function.iterate_succ_apply' ..
  have hm : Antitone (fun n => f (u n)) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [hu]
    exact (hg' _).trans (mul_le_of_le_one_left (hf0 _) hr1.le)
  have hf_lim : Tendsto (fun n => f (u n)) atTop (𝓝 0) := by
    have hb (n : ℕ) : f (u n) ≤ r ^ n * f a := by
      induction n with
      | zero => simp [u]
      | succ n ih =>
        rw [hu, pow_succ', mul_assoc]
        exact (hg' _).trans (mul_le_mul_of_nonneg_left ih hr)
    exact squeeze_zero (fun _ => hf0 _) hb
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).mul_const (f a))
  have hd (n m) (hn : n ≤ m) : dist (u m) (u n) ≤ C * f (u n) := by
    induction m, hn using Nat.le_induction with
    | base => simpa using mul_nonneg hC (hf0 (u n))
    | succ m hnm ih =>
      rw [hu]
      exact (IsUltrametricDist.dist_triangle_max _ (u m) _).trans <| max_le
        ((hg _).trans (mul_le_mul_of_nonneg_left (hm hnm) hC)) ih
  have hcs : CauchySeq u := by
    have hl : Tendsto (fun n => C * f (u n)) atTop (𝓝 0) := by simpa using hf_lim.const_mul C
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := (hl.eventually (gt_mem_nhds hε)).exists
    exact ⟨n, fun m hm => (hd _ _ hm).trans_lt hn⟩
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hcs
  exact ⟨b, le_of_tendsto' (hb.dist tendsto_const_nhds) (fun n => hd 0 n (Nat.zero_le _)),
    tendsto_nhds_unique ((hf.tendsto b).comp hb) hf_lim⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [IsUltrametricDist E] [CompleteSpace E] {r C : ℝ}

/-- Improve controlled approximate preimages to exact preimages. -/
lemma exists_preimage_of_approx
    {G : Type*} [FunLike G E F] [AddMonoidHomClass G E F] (f : G) (hf : Continuous f)
    (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
    (h : ∀ y, ∃ x, ‖x‖ ≤ C * ‖y‖ ∧ ‖y - f x‖ ≤ r * ‖y‖) (y : F) :
    ∃ x, ‖x‖ ≤ C * ‖y‖ ∧ f x = y := by
  obtain ⟨x, hx, hx'⟩ := exists_exact ((continuous_const (y := y)).sub hf).norm
    (fun _ => norm_nonneg _) hr hr1 hC (by
      intro x
      obtain ⟨z, hz, hz'⟩ := h (y - f x)
      exact ⟨x + z, by simpa using hz, by simpa [sub_add_eq_sub_sub] using hz'⟩) 0
  exact ⟨x, by simpa using hx, by symm; simpa [sub_eq_zero] using hx'⟩

end OAI.ArithmeticGeometry.Langlands.NA
