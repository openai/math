module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Choosing offset for rounding
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

variable {T : Type} [Fintype T]

structure Jitter (n : ℕ) (x w : T → ℝ) where
  offset : ℝ
  mem : offset ∈ Set.Ico 0 1
  bad : Finset T
  good {t} : t ∉ bad → ∀ z : ℤ, 1/(4*(n:ℝ)) ≤ |x t + offset - z|
  le : (∀ t, 0 ≤ w t) → ∑ t ∈ bad, w t ≤ (∑ t, w t) / n

namespace Jitter

private noncomputable def step (n i : ℕ) : ℝ := i / (2*(n:ℝ))

variable {n i j : ℕ}

private lemma step_mem (hi : i < n) : step n i ∈ Set.Ico 0 (1/2) := by
  have hp : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hi
  have hi' : (i:ℝ) < n := by exact_mod_cast hi
  unfold step
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hp.le)
  · field_simp
    linarith

private lemma collide (hi : i < n) (hj : j < n) {a : ℝ} {s t : ℤ}
    (hs : |a + step n i - s| < 1/(4*(n:ℝ)))
    (ht : |a + step n j - t| < 1/(4*(n:ℝ))) : i = j := by
  rw [abs_lt] at hs ht
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.zero_lt_of_lt hi
  have hp : (0:ℝ) < n := by linarith
  have st : s = t := by
    apply sub_eq_zero.mp
    apply Int.abs_lt_one_iff.mp
    have hi' := step_mem hi
    have hj' := step_mem hj
    have rad : 1/(4*(n:ℝ)) ≤ 1/4 := by field_simp; linarith
    have : |(s:ℝ) - t| < 1 := abs_lt.mpr (by constructor <;>
      linarith [hi'.1, hi'.2, hj'.1, hj'.2])
    exact_mod_cast this
  subst t
  have ij : (i:ℤ) = j := by
    apply sub_eq_zero.mp
    apply Int.abs_lt_one_iff.mp
    unfold step at hs ht
    obtain ⟨hs₀, hs₁⟩ := hs
    obtain ⟨ht₀, ht₁⟩ := ht
    field_simp at hs₀ hs₁ ht₀ ht₁
    have : |(i:ℝ) - j| < 1 := abs_lt.mpr (by constructor <;> linarith)
    exact_mod_cast this
  exact_mod_cast ij

lemma nonempty (hn : 0 < n) (x w : T → ℝ) : Nonempty (Jitter n x w) := by
  classical
  by_cases hw : ∀ t, 0 ≤ w t
  · let B (i : ℕ) := Finset.univ.filter fun t =>
      ∃ z : ℤ, |x t + step n i - z| < 1/(4*(n:ℝ))
    have dis : Set.PairwiseDisjoint (Finset.range n : Set ℕ) B := by
      intro i hi j hj hij
      apply Finset.disjoint_left.mpr
      intro t ti tj
      obtain ⟨_, s, hs⟩ := Finset.mem_filter.mp ti
      obtain ⟨_, u, hu⟩ := Finset.mem_filter.mp tj
      exact hij (collide (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hs hu)
    have bound : ∑ i ∈ Finset.range n, ∑ t ∈ B i, w t ≤
        ∑ _i ∈ Finset.range n, (∑ t, w t) / n := by
      have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [← Finset.sum_biUnion dis, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_div_cancel₀ _ hn']
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ => hw t
    obtain ⟨i, hi, hle⟩ := Finset.exists_le_of_sum_le (by exact ⟨0, Finset.mem_range.mpr hn⟩) bound
    have m := step_mem (Finset.mem_range.mp hi)
    refine ⟨⟨step n i, ⟨m.1, m.2.trans (by norm_num)⟩, B i, ?_, fun _ => hle⟩⟩
    intro t ht z
    exact le_of_not_gt fun h => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, h⟩)
  · exact ⟨⟨0, ⟨le_rfl, zero_lt_one⟩, Finset.univ,
      fun h => (h (Finset.mem_univ _)).elim, fun h => (hw h).elim⟩⟩

end Jitter
end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
