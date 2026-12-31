module

public import OAI.NumberTheory.Langlands.Degree.Course
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integral of the strict-threshold optimizer rank
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Degree

variable {L : Type*} [CompleteLattice L] [Ranked L]
variable (D : Degree L) {a b c x y : L}

open intervalIntegral

private lemma sub_integral {f g : ℝ → ℝ} (hg : Monotone g)
    (h : ∀ x y, (y - x) * g x ≤ f y - f x) (a b : ℝ) :
    f b - f a = ∫ t in a..b, g t := by
  have bound (n : ℕ) (x y : ℝ) (hxy : x ≤ y) :
      2^n * |(f y - f x) - ∫ t in x..y, g t| ≤ (y - x) * (g y - g x) := by
    induction n generalizing x y with
    | zero =>
      have h₁ := integral_mono_on (μ := MeasureTheory.volume) hxy
        (intervalIntegrable_const (c := g x)) hg.intervalIntegrable
        (fun _ ht => hg ht.1)
      have h₂ := integral_mono_on (μ := MeasureTheory.volume) hxy
        hg.intervalIntegrable (intervalIntegrable_const (c := g y))
        (fun _ ht => hg ht.2)
      rw [integral_const, smul_eq_mul] at h₁ h₂
      rw [pow_zero, one_mul, abs_le]
      constructor <;> linarith only [h₁, h₂, h x y, h y x]
    | succ n ih =>
      let m := (x + y) / 2
      rw [pow_succ, ← integral_add_adjacent_intervals (b := m)
        hg.intervalIntegrable hg.intervalIntegrable,
        show f y - f x = (f m - f x) + (f y - f m) by ring, add_sub_add_comm]
      refine le_trans (mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity)) ?_
      unfold m
      linarith only [ih x ((x+y)/2) (by linarith), ih ((x+y)/2) y (by linarith)]
  wlog hab : a ≤ b generalizing a b
  · rw [integral_symm, ← this b a (le_of_not_ge hab), neg_sub]
  rw [← sub_eq_zero]
  by_contra he
  have hp : 0 < |(f b - f a) - ∫ t in a..b, g t| := abs_pos.mpr he
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((b-a) * (g b-g a) / _) one_lt_two
  exact not_lt_of_ge (bound n a b hab) ((div_lt_iff₀ hp).mp hn)

theorem capacity_sub_eq_integral [CutOK L] (b : L) (s t : ℝ) :
    D.capacity b t - D.capacity b s = ∫ r in s..t, rk (D.course b r) :=
  sub_integral (D.course_rk_monotone _) (D.course_secant _) _ _

end OAI.NumberTheory.Langlands.Degree
