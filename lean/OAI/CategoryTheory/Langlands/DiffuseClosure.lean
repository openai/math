module

public import OAI.CategoryTheory.Langlands.HaveInfiniteDiffuse.ExtendedDiffuse
import OAI.NumberTheory.Langlands.Pencil.PencilScalar
import OAI.NumberTheory.Langlands.PencilTensor
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Basic.ENNReal.Inv

/-! # Closure: pencil monicity -/

public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac ENNReal

private theorem squeeze (k a b : ℝ≥0∞) (d : ℕ)
    (ha : a ≠ ∞) (hb : b ≠ ∞) (small : k ≤ b * a)
    (h : ∀ n : ℕ, n • (k * a ^ n) ≤ d • (b * a ^ (n+1))) :
    k = 0 := by
  by_cases e : a = 0
  · simpa [e] using small
  by_contra hk
  have bound (n : ℕ) : n * k ≤ d * (b * a) := by
    rw [← ENNReal.mul_le_mul_iff_left (pow_ne_zero n e) (ENNReal.pow_ne_top ha)]
    simpa only [nsmul_eq_mul, pow_succ', mul_assoc] using h n
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hk
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) (ENNReal.mul_ne_top hb ha))
  exact hn.not_ge (bound n)

instance haveInfiniteDiffuse : HaveInfiniteDiffuse where
  monic {C} _ _ _ ℓ faith tensor {L} hl {_} ht E hf {d} s hm hc := by
    rw [Mor.monic_iff_ker, ← faith.sb_eq_zero]
    refine squeeze _ _ _ _ hl hf ?_ (Pencil.amplified ℓ tensor ht E s hm hc)
    rw [← tensor, ← ℓ.sb_top]
    exact ℓ.sb_mono le_top

instance haveDiffuse : HaveDiffuse where
  pencil_cocountable := Pencil.cocountable
  pencil_monic {C} _ _ _ _ {L _} ht E {d} s hm hc := by
    let l := len C
    let ℓ : Length C ℝ≥0∞ :=
      { toFun X := ENNReal.ofReal (l X)
        zero := by simp
        add h := by rw [l.add h, ENNReal.ofReal_add (l.nonneg _) (l.nonneg _)]
        nonneg _ := zero_le }
    have fin (X) : ℓ X ≠ ∞ := ENNReal.ofReal_ne_top
    refine HaveInfiniteDiffuse.monic ℓ ?_ ?_ (fin L) ht E (fin _) s hm hc
    · intro X h
      exact len_faithful C X ((ENNReal.ofReal_eq_zero.mp h).antisymm (l.nonneg _))
    · intro X Y
      dsimp only [ℓ,l]
      rw [len_tObj, ENNReal.ofReal_mul (l.nonneg _)]
