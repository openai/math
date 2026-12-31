module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Normalized power-rank recurrence
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

structure Curve where
  r : ℕ → ℝ
  nonneg (i) : 0 ≤ r i
  le (i) : r i ≤ 1
  zero : r 0 = 1
  slope (i) : 0 ≤ r i - 2*r (i+1) + r (i+2)

namespace Curve

def Gain (w : ℝ) (a b : Curve) : Prop :=
  ∀ i, w * (a.r i - 2*a.r (i+1) + a.r (i+2)) ≤ b.r (i+1) - a.r (i+1)

theorem drop_le (a : Curve) (k : ℕ) :
    ((k:ℝ)+1) * (a.r k - a.r (k+1)) + a.r (k+1) ≤ 1 := by
  induction k with
  | zero => simpa using a.le 0
  | succ k ih =>
    have := mul_nonneg (show (0:ℝ) ≤ (k:ℝ)+1 by positivity) (a.slope k)
    push_cast
    linarith

def energy (a : Curve) : ℕ → ℝ
  | 0 => 0
  | k+1 => a.energy k + a.r (k+1)

theorem energy_bounds (a : Curve) (k : ℕ) : 0 ≤ a.energy k ∧ a.energy k ≤ k := by
  induction k with
  | zero => simp [energy]
  | succ k ih =>
    rw [energy,Nat.cast_succ]
    exact ⟨add_nonneg ih.1 (a.nonneg _), add_le_add ih.2 (a.le _)⟩

variable {a b : Curve} {w : ℝ}

theorem Gain.mono (h : Gain w a b) (hw : 0 ≤ w) : a.r 1 ≤ b.r 1 :=
  sub_nonneg.mp ((mul_nonneg hw (a.slope 0)).trans (h 0))

theorem Gain.inc (h : Gain w a b) (k : ℕ) :
    w * (1 - a.r 1 - (a.r k - a.r (k+1))) ≤ b.energy k - a.energy k := by
  induction k with
  | zero => simp [energy, a.zero]
  | succ k ih =>
    rw [energy,energy]
    linarith [h k]

theorem growth (r : ℕ → Curve) (hw : 0 ≤ w) (h : ∀ n, Gain w (r n) (r (n+1)))
    (k : ℕ) (e : ℝ) (he : 1 ≤ ((k:ℝ)+1)*e) (n : ℕ) :
    (n:ℝ) * w * (1 - (r n).r 1 - e) ≤ (r n).energy k := by
  induction n with
  | zero => simpa using ((r 0).energy_bounds k).1
  | succ n ih =>
    have d : (r n).r k - (r n).r (k+1) ≤ e := by
      refine le_of_mul_le_mul_left ?_ (show 0 < (k:ℝ)+1 by positivity)
      linarith [(r n).drop_le k, (r n).nonneg (k+1)]
    push_cast
    linarith [(h n).inc k, mul_le_mul_of_nonneg_left d hw,
      mul_le_mul_of_nonneg_left ((h n).mono hw)
        (show 0 ≤ ((n:ℝ)+1)*w by positivity)]
theorem pump (ε : ℝ) (hε : 0 < ε) :
    ∃ L > 0, ∀ (r : ℕ → Curve) (w : ℝ), 0 ≤ w → (∀ n, Gain w (r n) (r (n+1))) →
      ∀ n : ℕ, L ≤ (n:ℝ)*w → 1 - (r n).r 1 ≤ ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / (ε/2))
  have := (div_lt_iff₀ (by positivity)).mp hk
  refine ⟨((k:ℝ)+1) / (ε/2), by positivity, fun r w hw h n hn => ?_⟩
  have late := (div_le_iff₀ (by positivity)).mp hn
  have low := (growth r hw h k (ε/2) (by linarith) n).trans ((r n).energy_bounds k).2
  have pos : 0 < (n:ℝ)*w := lt_of_lt_of_le (by positivity) hn
  exact le_of_mul_le_mul_left (by linarith) pos

end Curve

end OAI.ArithmeticGeometry.Langlands.Script.Generic
