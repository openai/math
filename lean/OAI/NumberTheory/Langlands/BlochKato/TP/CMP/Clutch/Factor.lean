module
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Ring

/-! # Extracting small factors in the pressure estimate by making leaf widths zero -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
open scoped ENNReal

/-- `OK n w x`: state with `n+1` narrow leaves and weight ≤ `w`.
`Z x`: one of the leaves has width exactly zero.

* With just one narrow leaf, need a bound `A`.
* Else, raise one leaf to width zero. This costs marking that leaf
  (one less leaf; weight gains `γ`). If there is an existing zero leaf,
  pick the change at another leaf; raised situation then costs zero.
-/
theorem factorByZero {X : Type}
    (OK : ℕ → ℝ≥0∞ → X → Prop) (Z : X → Prop)
    (L : ℕ → X → ℝ≥0∞) (A γ : ℝ≥0∞)
    (one : ∀ w x, OK 0 w x → L 0 x ≤ w * A)
    (raise : ∀ n w x, OK (n+1) w x →
      ∃ y z : X, OK (n+1) w y ∧ OK n (w*γ) z ∧ Z y ∧
        L (n+1) x ≤ L (n+1) y + L n z ∧
        (Z x → L (n+1) y = 0 ∧ Z z)) :
    ∀ n w x, OK n w x → L n x ≤ w * γ^n * A * (n+1) := by
  suffices h : ∀ n w x, OK n w x →
      L n x ≤ w * γ^n * A * (n+1) ∧ (Z x → L n x ≤ w * γ^n * A) from
    fun n w x hx => (h n w x hx).1
  intro n
  induction n with
  | zero =>
    intro w x hx
    simp [one w x hx]
  | succ n ih =>
    intro w
    have improved x (hx : OK (n+1) w x) (zx : Z x) :
        L (n+1) x ≤ w * γ^(n+1) * A := by
      obtain ⟨y, z, -, hz, -, h, hy⟩ := raise n w x hx
      rw [(hy zx).1, zero_add] at h
      rw [pow_succ', ← mul_assoc w γ]
      exact h.trans ((ih _ _ hz).2 (hy zx).2)
    intro x hx
    refine ⟨?_, improved x hx⟩
    obtain ⟨y, z, hy, hz, zy, h, -⟩ := raise n w x hx
    refine h.trans ((add_le_add (improved y hy zy) (ih _ _ hz).1).trans ?_)
    rw [Nat.cast_succ, pow_succ', ← mul_assoc w γ]
    exact (by ring : _ = _).le

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
