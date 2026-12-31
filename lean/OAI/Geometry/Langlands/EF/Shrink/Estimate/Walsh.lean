module

public import OAI.Geometry.Langlands.EF.Shrink.Estimate.Warm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Walsh calculation for the shear estimate. -/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink.Estimate

theorem card_bits (n : ℕ) : Fintype.card (Bits2 n) = 2^n := by
  simp [Bits2, ZMod.card]

namespace Walsh

open Finset

variable {n k l : ℕ}

def dot (a b : Bits2 n) : ZMod 2 :=
  ∑ i, a i * b i

theorem dot_symm (a b : Bits2 n) : dot a b = dot b a :=
  sum_congr rfl (fun _ _ => mul_comm ..)

theorem dot_add (a b c : Bits2 n) : dot a (b+c) = dot a b + dot a c := by
  simp [dot, mul_add, sum_add_distrib]

theorem dot_coord (a : Bits2 n) (i) (u : ZMod 2) :
    dot a (fun j => if i = j then u else 0) = a i * u := by
  simp [dot]

def parity (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

private theorem parity_sub (x y : ZMod 2) : parity (x-y) = parity x * parity y := by
  have e : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases e x with rfl | rfl <;> rcases e y with rfl | rfl <;> simp [parity]

def sgn (a b : Bits2 n) : ℝ :=
  parity (dot a b)

private theorem sgn_zero (a : Bits2 n) : sgn a 0 = 1 := by
  simp [sgn, parity, dot]

private theorem sgn_symm (a b : Bits2 n) : sgn a b = sgn b a :=
  congrArg parity (dot_symm ..)

private theorem sgn_sub (a b c : Bits2 n) :
    sgn a (b-c) = sgn a b * sgn a c := by
  unfold sgn
  have h := dot_add a (b-c) c
  rw [sub_add_cancel] at h
  rw [eq_sub_iff_add_eq.mpr h.symm, parity_sub]

private theorem cancel {a : Bits2 n} (ha : a ≠ 0) :
    ∑ b, sgn a b = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  let c : Bits2 n := fun j => if i = j then 1 else 0
  have hc : sgn a c = -1 := by simp [sgn, c, dot_coord, parity, hi]
  have h : ∑ b, sgn a (b-c) = ∑ b, sgn a b :=
    by simpa only [sub_eq_add_neg] using! Equiv.sum_comp (Equiv.addRight (-c)) (sgn a)
  simp_rw [sgn_sub, hc, ← sum_mul] at h
  linarith

private theorem orth (x y : Bits2 n) :
    ∑ a, sgn a x * sgn a y = if x = y then 2^n else 0 := by
  simp_rw [← sgn_sub]
  split
  · subst y
    simp [sgn_zero]
  · simp_rw [sgn_symm _ (x-y)]
    exact cancel (sub_ne_zero.mpr ‹_›)

def ft (x : Bits2 n → ℝ) (a : Bits2 n) : ℝ :=
  ∑ t, sgn a t * x t

private theorem ft_zero (x : Bits2 n → ℝ) :
    ft x 0 = ∑ t, x t := by
  simp_rw [ft, sgn_symm 0, sgn_zero, one_mul]

private theorem parseval (x : Bits2 n → ℝ) :
    ∑ a, ft x a ^ 2 = 2^n * ∑ t, x t ^ 2 := by
  simp_rw [ft, sq, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  simp_rw [mul_mul_mul_comm (sgn _ _) (x _), ← sum_mul, orth]
  simp

private theorem variance (x : Bits2 n → ℝ) (μ : ℝ) (hμ : ∑ t, x t = 2^n * μ) :
    2^n * ∑ t, (x t - μ)^2 =
      ∑ a, if a = 0 then 0 else ft x a ^ 2 := by
  rw [← parseval (fun t => x t - μ)]
  refine sum_congr rfl fun a _ => ?_
  split
  · subst a
    rw [ft_zero, sum_sub_distrib, hμ]
    simp
  · simp_rw [ft, mul_sub, sum_sub_distrib, ← sum_mul, cancel ‹_›, zero_mul, sub_zero]

/-- Unnormalized transform in two indices. -/
def ft2 (x : Bits2 k → Bits2 l → ℝ) (b : Bits2 k) (a : Bits2 l) : ℝ :=
  ft (fun c => ft (x c) a) b

private theorem parseval2 (x : Bits2 k → Bits2 l → ℝ) :
    ∑ a, ∑ b, ft2 x b a ^ 2 = 2^k * (2^l * ∑ c, ∑ t, x c t ^ 2) := by
  simp_rw [ft2, parseval, ← mul_sum]
  rw [sum_comm]
  simp_rw [parseval, ← mul_sum]

private theorem ft_X (x : Bits2 k → Bits2 l → ℝ)
    (h : Bits2 k → Bits2 l) (a : Bits2 l) (b : Bits2 k)
    (dual : ∀ c, dot a (h c) = dot b c) :
    ft (fun t => ∑ c, x c (t + h c)) a = ft2 x b a := by
  simp_rw [ft2, ft, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  refine Fintype.sum_equiv (Equiv.addRight (h c)) _ _ fun t => ?_
  change _ = _ * (sgn a (t + h c) * x c (t + h c))
  have : sgn a t = sgn a (t + h c) * sgn b c := by
    conv_lhs => rw [← add_sub_cancel_right t (h c), sgn_sub]
    rw [show sgn a (h c) = sgn b c from congrArg parity (dual c)]
  rw [this, mul_comm _ (sgn b c), mul_assoc]

/-- Collision bound on the dual side implies the shear variance estimate. -/
theorem of_collision (s : Tests k l → (Bits2 k →+ Bits2 l))
    (d : Tests k l → Bits2 l → Bits2 k)
    (dual : ∀ i a c, dot a (s i c) = dot (d i a) c)
    (bound : ∀ a, a ≠ 0 → ∀ b, (∑ i, if d i a = b then (1:ℝ) else 0) * 2^k ≤
      Fintype.card (Tests k l) * (2:ℝ)) :
    ShearSpec s := by
  intro x μ
  let X i t := ∑ c, x c (t + s i c)
  let F b a := ft2 x b a ^ 2
  have hm (i) : ∑ t, X i t = 2^l * μ := by
    unfold X μ
    rw [sum_comm, mul_div_cancel₀ _ (by positivity : (2:ℝ)^l ≠ 0)]
    exact sum_congr rfl fun c _ => Equiv.sum_comp (Equiv.addRight (s i c)) (x c)
  have hx (i a) : ft (X i) a ^ 2 = F (d i a) a := by
    unfold X F
    rw [ft_X x (s i) a _ (dual i a)]
  let N : ℝ := Fintype.card (Tests k l)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^k*2^l by positivity)
  calc
    _ = 2^k * ∑ i, ∑ a, if a = 0 then 0 else F (d i a) a := by
      rw [mul_assoc, mul_sum (a := (2:ℝ)^l)]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      simpa only [hx] using variance (X i) μ (hm i)
    _ ≤ (N*2) * ∑ a, ∑ b, F b a := by
      rw [sum_comm, mul_sum, mul_sum]
      refine sum_le_sum fun a _ => ?_
      by_cases ha : a = 0
      · simp only [ha, ↓reduceIte, sum_const_zero, mul_zero]
        unfold F N
        positivity
      simp_rw [ite_eq_right ha]
      calc
        _ = 2^k * ∑ i, ∑ b, (if d i a = b then (1:ℝ) else 0) * F b a := by simp
        _ ≤ _ := by
          rw [sum_comm, mul_sum, mul_sum]
          refine sum_le_sum fun b _ => ?_
          rw [← sum_mul, ← mul_assoc, mul_comm ((2:ℝ)^k)]
          exact mul_le_mul_of_nonneg_right (bound a ha b) (sq_nonneg _)
    _ = _ := by unfold F N; rw [parseval2]; ring

end Walsh
end OAI.Geometry.Langlands.EF.Shrink.Estimate
