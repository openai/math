module

public import OAI.NumberTheory.Langlands.EngineSide
import OAI.NumberTheory.Langlands.PairBasic
import OAI.NumberTheory.Langlands.Concave.Moreau
import Mathlib.Tactic.LinearCombination

/-!
# Soft slope estimate
-/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

theorem gentle_slope {X : Type} [MetricSpace X] [CAT0 X] [CompleteSpace X]
    {D : DegreePair X} (h : D.HasReserve 0) {x ε L} (hx : x ∈ D.dom) (p : 0 < L)
    (u : ∀ y ∈ D.dom, D.mix 1 1 y - D.mix 1 1 x ≤ L * dist y x + ε)
    (o) (y) (hy : y ∈ (D.side o).dom) :
    D.side o y - D.side o x ≤ L * dist y x + ε := by
  by_cases e : y = x
  · subst y; simpa using u x hx
  set t := dist y x / L
  have ht : 0 < t := div_pos (dist_pos.mpr e) p
  have eq : dist y x = L * t := (mul_div_cancel₀ _ p.ne').symm
  have b : (D.mix 1 1).M t x ≤ D.mix 1 1 x + ε + L^2 * t / 2 := by
    refine Concave.M_le _ fun z hz => ?_
    rw [dist_comm]
    field_simp
    linear_combination 2*t * u z hz + sq_nonneg (L*t-dist z x)
  rw [D.mix_one_one] at b
  have a := h (mul_pos ht zero_lt_one) (mul_pos ht zero_lt_one) x
  rw [DegreePair.surplus, D.M_mix_scale ht zero_lt_one zero_lt_one,mul_one,mul_zero,
    sub_sub, ← mul_add,sub_nonneg, mul_le_mul_iff_right₀ ht] at a
  have c : (D.side o).M t x ≤ D.side o x + ε + L^2 * t / 2 := by
    cases o <;> rw [DegreePair.side]
    · linear_combination a+b+D.v.le_M_self ht hx.2
    · linear_combination a+b+D.h.le_M_self ht hx.1
  have d := ((D.side o).le_M ht x hy).trans c
  rw [dist_comm, eq, show (L*t)^2/(2*t) = L^2*t/2 by field_simp] at d
  rw [eq]
  linear_combination d

end OAI.NumberTheory.Langlands.BlochKato.SR
