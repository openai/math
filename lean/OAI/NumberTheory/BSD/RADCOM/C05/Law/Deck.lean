module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

/-- Finite probability weights. -/
structure Deck where
  α : Type
  [fin : Fintype α]
  w : α → ℝ
  nonneg : ∀ a, 0 ≤ w a
  sum : ∑ a, w a = 1

attribute [instance] Deck.fin

namespace Deck

variable (D : Deck)

def avg (f : D.α → ℝ) : ℝ := ∑ a, D.w a * f a

theorem avg_congr {f g : D.α → ℝ} (h : ∀ a, f a = g a) : D.avg f = D.avg g :=
  congrArg D.avg (funext h)

@[simp] theorem avg_const (c : ℝ) : D.avg (fun _ => c) = c := by
  rw [avg, ← Finset.sum_mul, D.sum, one_mul]

theorem avg_add (f g : D.α → ℝ) :
    D.avg (fun a => f a + g a) = D.avg f + D.avg g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_neg (f : D.α → ℝ) :
    D.avg (fun a => -f a) = -D.avg f := by
  simp only [avg, mul_neg, Finset.sum_neg_distrib]

theorem avg_sub (f g : D.α → ℝ) :
    D.avg (fun a => f a - g a) = D.avg f - D.avg g := by
  simp only [sub_eq_add_neg, avg_add, avg_neg]

theorem avg_const_mul (c : ℝ) (f : D.α → ℝ) :
    D.avg (fun a => c * f a) = c * D.avg f := by
  rw [avg, avg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem avg_mul_const (f : D.α → ℝ) (c : ℝ) :
    D.avg (fun a => f a * c) = D.avg f * c := by
  simpa only [mul_comm c] using D.avg_const_mul c f

theorem avg_div (f : D.α → ℝ) (c : ℝ) :
    D.avg (fun a => f a / c) = D.avg f / c := by
  simp only [div_eq_mul_inv, avg_mul_const]

theorem avg_sum {ι : Type*} (s : Finset ι) (f : ι → D.α → ℝ) :
    D.avg (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, D.avg (f i) := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_comm

theorem avg_le {f g : D.α → ℝ} (h : ∀ a, f a ≤ g a) : D.avg f ≤ D.avg g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (D.nonneg _)

theorem avg_nonneg {f : D.α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ D.avg f :=
  Finset.sum_nonneg fun a _ => mul_nonneg (D.nonneg _) (h a)

theorem abs_avg (f : D.α → ℝ) : |D.avg f| ≤ D.avg (fun a => |f a|) := by
  apply abs_le'.mpr
  refine ⟨D.avg_le fun _ => le_abs_self _, ?_⟩
  rw [← avg_neg]
  exact D.avg_le fun _ => neg_le_abs _

theorem avg_pow_le (f : D.α → ℝ) (n : ℕ) :
    |D.avg f| ^ n ≤ D.avg (fun a => |f a| ^ n) := by
  refine (pow_le_pow_left₀ (abs_nonneg _) (D.abs_avg f) n).trans ?_
  exact (convexOn_pow n).map_sum_le (p := fun a => |f a|) (fun _ _ => D.nonneg _) D.sum
    (fun _ _ => Set.mem_Ici.mpr (abs_nonneg _))

theorem avg_sq_le (f : D.α → ℝ) :
    (D.avg f) ^ 2 ≤ D.avg (fun a => (f a) ^ 2) := by
  simpa only [sq_abs] using D.avg_pow_le f 2

theorem avg_mul_sq_le (f g : D.α → ℝ) :
    (D.avg (fun a => f a * g a)) ^ 2 ≤ D.avg (fun a => f a ^ 2) * D.avg (fun a => g a ^ 2) := by
  unfold avg
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun _ _ => mul_nonneg (D.nonneg _) (sq_nonneg _))
    (fun _ _ => mul_nonneg (D.nonneg _) (sq_nonneg _)) ?_
  intro i _
  exact le_of_eq (by ring)

theorem avg_add_pow_le (f g : D.α → ℝ) (n : ℕ) :
    D.avg (fun a => |f a + g a| ^ n) ≤
      2 ^ n * (D.avg (fun a => |f a| ^ n) + D.avg (fun a => |g a| ^ n)) := by
  rw [← avg_add, ← avg_const_mul]
  apply D.avg_le
  intro a
  have : |f a + g a| ≤ 2 * max |f a| |g a| := by
    rw [two_mul]
    exact (abs_add_le _ _).trans <| add_le_add (le_max_left ..) (le_max_right ..)
  refine (pow_le_pow_left₀ (abs_nonneg _) this n).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
  rcases max_choice |f a| |g a| with h|h <;> rw [h]
  · exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
  exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _)

theorem avg_add_sq_le (f g : D.α → ℝ) :
    D.avg (fun a => (f a + g a) ^ 2) ≤
      4 * (D.avg (fun a => f a ^ 2) + D.avg (fun a => g a ^ 2)) := by
  simpa only [sq_abs, show (2:ℝ)^2 = 4 by norm_num] using D.avg_add_pow_le f g 2

end Deck

end OAI.NumberTheory.BSD.RADCOM.C05
