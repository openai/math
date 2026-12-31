module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.System
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Layout

/-!
# The shifted grid

The subdivision in measurements:R:resolution, of step h=1/H.
All Layout requirements are eventually met for fixed maximum arity N.
Use δ=h², ρ=h³ for separation and μ=h⁵ for bins.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Kaleid

open Zoom Film Filter
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

open Air

structure Fine (N H : ℕ) : Prop where
  arity : 2 ≤ N
  pos : 0 < H
  narrow : N * (W N N * h H) < 1/(N+1:ℝ)
  tiny : count N * (4*h H) ≤ 1

variable {N H : ℕ}

lemma eventually_fine (hn : 2 ≤ N) : ∀ᶠ H in atTop, Fine N H := by
  have t : Tendsto h atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have t₁ := (t.const_mul (W N N)).const_mul (N : ℝ)
  have t₂ := (t.const_mul 4).const_mul (count N : ℝ)
  simp only [mul_zero] at t₁ t₂
  filter_upwards [eventually_gt_atTop 0,
    t₁.eventually (gt_mem_nhds (show 0 < 1/(N+1:ℝ) by positivity)),
    t₂.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with H pos n s using ⟨hn,pos,n,le_of_lt s⟩

namespace Fine
variable (f : Fine N H)
include f

lemma h_pos : 0 < h H := by unfold h; have := f.pos; positivity

lemma h_le : h H ≤ 1 :=
  one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (show (1:ℝ) ≤ H by exact_mod_cast f.pos) |>.trans (by norm_num)

lemma small : (1:ℝ) < N+1 := by
  have : (2:ℝ) ≤ N := by exact_mod_cast f.arity
  linarith

lemma unit : H * h H = (1:ℝ) :=
  mul_one_div_cancel (by have := f.pos; positivity)

lemma step_cut (p : Fin H) : 0 < subdiv N p ∧ subdiv N p < 1 := by
  refine ⟨mul_pos (by positivity) f.h_pos,?_⟩
  refine lt_of_lt_of_eq (mul_lt_mul_of_pos_right ?_ f.h_pos) f.unit
  exact lt_of_lt_of_le (add_lt_add_right ((div_lt_one (by positivity)).mpr f.small) _)
    (by exact_mod_cast p.isLt)

lemma increasing (i : Fin (H+1)) : endpt N H i.val < endpt N H (i.val+1) := by
  obtain ⟨i,b⟩ := i
  change endpt N H i < endpt N H (i+1)
  cases i with
  | zero =>
    rw [endpt_zero, endpt_cut N (⟨0,f.pos⟩ : Fin H)]
    exact (f.step_cut _).1
  | succ j =>
    rw [endpt_cut N (⟨j, by omega⟩ : Fin H)]
    by_cases k : j+1 = H
    · rw [show j+1+1 = H+1 by omega,endpt_one]
      exact (f.step_cut _).2
    rw [endpt_cut N (⟨j+1, by omega⟩ : Fin H)]
    refine mul_lt_mul_of_pos_right ?_ f.h_pos
    norm_num

lemma price (n : ℕ) (l : n ≤ N) :
    n * (W N N * h H^2) < (1/(N+1:ℝ))*h H := by
  rw [sq, ← mul_assoc (W N N), ← mul_assoc]
  refine mul_lt_mul_of_pos_right (lt_of_le_of_lt ?_ f.narrow) f.h_pos
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast l) (mul_nonneg (W_nn ..) f.h_pos.le)

lemma above (p : Fin H) : W N N * h H^2 < subdiv N p := by
  have := f.price 1 (le_trans (by decide) f.arity)
  rw [Nat.cast_one,one_mul] at this
  exact this.trans_le (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity)) f.h_pos.le)

lemma spacing {s : Finset ℕ} (l : s.card ≤ N) (p : ℕ → Fin H) :
    s.card * (W N N * h H^2) < |(∑ i ∈ s, subdiv N (p i)) - 1| := by
  rcases Nat.eq_zero_or_pos s.card with e|pos
  · simp [Finset.card_eq_zero.mp e]
  let k := ∑ i ∈ s, (p i).val
  have eq : (∑ i ∈ s, subdiv N (p i)) - 1 =
      (k + s.card * (1/(N+1:ℝ)) - H) * h H := by
    unfold k subdiv
    rw [sub_mul,f.unit,← Finset.sum_mul, Finset.sum_add_distrib]
    simp
  rw [eq,abs_mul,abs_of_pos f.h_pos]
  apply (f.price _ l).trans_le
  apply mul_le_mul_of_nonneg_right _ f.h_pos.le
  have u : 0 ≤ 1/(N+1:ℝ) := by positivity
  rcases lt_or_ge k H with lt|ge
  · have b : (s.card+1)*(1/(N+1:ℝ)) ≤ 1 :=
      calc
      _ ≤ ((N:ℝ)+1)*(1/(N+1:ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right l 1) u
      _ = 1 := mul_one_div_cancel (by positivity)
    have : (k:ℝ)+1 ≤ H := by exact_mod_cast lt
    exact (le_abs.mpr (.inr (by linarith)))
  · have b := le_mul_of_one_le_left u (show (1:ℝ) ≤ s.card by exact_mod_cast pos)
    have : (H:ℝ) ≤ k := by exact_mod_cast ge
    exact (le_abs.mpr (.inl (by linarith)))

def layout (f : Fine N H) : Layout (Fin H) where
  N := N
  cut := subdiv N
  δ := h H^2
  ρ := h H^3
  μ := h H^5
  δ_pos := pow_pos f.h_pos _
  ρ_pos := pow_pos f.h_pos _
  μ_pos := pow_pos f.h_pos _
  μ_le := pow_le_one₀ f.h_pos.le f.h_le
  scale := (pow_add _ 2 3).le
  small := by
    linarith only [mul_le_mul_of_nonneg_right f.tiny (sq_nonneg (h H))]
  above := f.above
  spacing := f.spacing

end Fine

end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
