module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Pool
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Discrepancy calculus at a pool

Paper 9 SR §42. Basic inequalities for costs and for propagation
through a midpoint or a thermal step.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Pool

variable {X : Type} (P : Pool X) {g : ℝ}

/-- Normalized solar separation. -/
def δ (g : ℝ) (x y : X) : ℝ :=
  dist (P.S g x) (P.S g y) / g

theorem defect_nonneg (g : ℝ) (m n : P) : 0 ≤ P.defect g m n := by
  refine div_nonneg ?_ (sq_nonneg _)
  unfold halfDist
  linear_combination dist_interp_sq_le m n 0
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) / 2

theorem η_nonneg (hg : 0 ≤ g) (m x) : 0 ≤ P.η g m x :=
  div_nonneg dist_nonneg hg

theorem δ_nonneg (hg : 0 ≤ g) (x y) : 0 ≤ P.δ g x y :=
  div_nonneg dist_nonneg hg

private theorem avg_dist (hg : 0 ≤ g) (m n a b : P) :
    dist (interp m n (1/2)) (interp a b (1/2)) / g ≤
      (dist m a / g + dist n b / g)/2 := by
  linear_combination dist_interp_interp_le m n a b
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) / g

theorem η_compare (hg : 0 ≤ g) (m n a b : P) (z) :
    P.η g (interp m n (1/2)) z ≤
      (dist m a / g + dist n b / g)/2 + P.η g (interp a b (1/2)) z := by
  unfold η
  linear_combination dist_triangle (interp m n (1/2)) (interp a b (1/2)) (P.S g z) / g +
    P.avg_dist hg m n a b

theorem pulse_η (hg : 0 ≤ g) (m n : P) (y z) :
    P.η (g/2) (interp m n (1/2)) y ≤
      P.η g m z + P.η (g/2) (interp (P.S g z) n (1/2)) y := by
  refine (P.η_compare (by positivity) m n (P.S g z) n y).trans ?_
  rw [dist_self, zero_div, add_zero, div_div_eq_mul_div]
  unfold η
  exact le_of_eq (by ring)

namespace Law

variable [MetricSpace X] [Zero X] {P} (h : P.Law)
include h

theorem δ_le (hg : 0 < g) (x y) : P.δ g x y ≤ dist x y :=
  (div_le_iff₀' hg).mpr (h.lip hg.le x y)

theorem Γ_nonneg (hg : 0 < g) (m x) : 0 ≤ P.Γ g m x :=
  (div_nonneg (sq_nonneg _) (by norm_num)).trans (h.lower hg m x)

theorem Γ_self (hg : 0 < g) (x) : P.Γ g (P.S g x) x = 0 :=
  le_antisymm ((h.upper hg x x).trans (halfDist_self _).le)
    (h.Γ_nonneg hg _ _)

theorem η_lip (hg : 0 < g) (m x y) : P.η g m y ≤ P.η g m x + dist x y := by
  refine LE.le.trans ?_ (add_le_add le_rfl (h.δ_le hg x y))
  unfold η δ
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle ..) hg.le

theorem Γ_mixed (hg : 0 < g) (m n x y) :
    P.Γ g m y - P.Γ g m x + (P.Γ g n x - P.Γ g n y) ≤ dist m n / g * dist x y := by
  unfold Γ
  linear_combination h.mixed m n x y / g

theorem change (hg : 0 < g) (m x y z) :
    P.Γ g m y - P.Γ g m z ≤ halfDist y x + P.η g m x * dist y z := by
  rw [halfDist_comm, dist_comm y z]
  unfold η
  linear_combination h.Γ_mixed hg m (P.S g x) z y +
    h.upper hg x y + h.Γ_nonneg hg (P.S g x) z

theorem change_two (hg : 0 < g) (m x y) :
    P.Γ g m y ≤ P.Γ g m x + halfDist y x + P.η g m x * dist y x := by
  linear_combination h.change hg m x y x

/-- Also used to charge a midpoint to Jensen gap. -/
theorem mid_Γ (hg : 0 < g) (m n x) :
    P.Γ g (interp m n (1/2)) x + P.defect g m n ≤
      (P.Γ g m x + P.Γ g n x)/2 - (dist m n / g)^2 / 8 := by
  rw [div_pow]
  unfold Γ defect halfDist
  linear_combination h.mid m n x / g

theorem mid_Γ' (hg : 0 < g) (m n x) :
    P.Γ g (interp m n (1/2)) x + P.defect g m n ≤
      (P.Γ g m x + P.Γ g n x)/2 :=
  (h.mid_Γ hg m n x).trans (sub_le_self _ (by positivity))

/-- CAT cost in comparing midpoints of solar points. -/
theorem solar_mid (hg : 0 < g) (x y z) :
    P.η g (interp (P.S g x) (P.S g y) (1/2)) z ^ 2 ≤
      (dist z x ^ 2 + dist z y ^ 2)/2 - P.δ g x y ^ 2 / 4 := by
  rw [dist_comm z x, dist_comm z y]
  have hsq (a) := pow_le_pow_left₀ (P.δ_nonneg hg.le a z) (h.δ_le hg a z) 2
  unfold η δ
  unfold δ at hsq
  simp only [div_pow] at *
  linear_combination dist_interp_sq_le (P.S g x) (P.S g y) (P.S g z)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) / g^2 + hsq x / 2 + hsq y / 2

theorem splice_Γ (hg : 0 < g) (m n x y z) :
    P.Γ g (interp m n (1/2)) z + P.defect g m n ≤
      (P.Γ g m x + P.Γ g n y)/2 +
        ((halfDist z x + halfDist z y)/2 - P.δ g x y ^ 2/8) +
        (P.η g m x * dist z x + P.η g n y * dist z y)/2 +
        (P.η g m x + P.η g n y) * dist x y / 4 := by
  have a : P.δ g x y - dist m n / g ≤ P.η g m x + P.η g n y := by
    unfold η δ
    rw [dist_comm m (P.S g x)]
    linear_combination dist_triangle (P.S g x) m (P.S g y) / g +
      dist_triangle m n (P.S g y) / g
  have b := (mul_le_mul_of_nonneg_right a (P.δ_nonneg hg.le x y)).trans
    (mul_le_mul_of_nonneg_left (h.δ_le hg x y)
      (add_nonneg (P.η_nonneg hg.le _ _) (P.η_nonneg hg.le _ _)))
  linear_combination h.mid_Γ hg m n z + h.change_two hg m x z / 2 +
    h.change_two hg n y z / 2 + b / 4 +
    sq_nonneg (P.δ g x y - dist m n / g) / 8

theorem pulse_Γ (hg : 0 < g) (m n x y) :
    P.Γ (g/2) (interp m n (1/2)) y + 4 * P.defect g m n ≤
      P.Γ g m y + P.Γ g m x + dist n 0 ^ 2 / g ^ 2 - (P.J n y - P.J n x) / g := by
  have b := h.mixed m n x 0
  rw [h.zero_right, h.zero_right] at b
  have k := sq_nonneg (dist m n / g - dist x 0)
  rw [sub_sq, div_pow] at k
  unfold Γ defect halfDist
  rw [div_pow, div_div_eq_mul_div, div_div_eq_mul_div]
  linear_combination 2 * h.mid m n y / g + b / g + k / 2

end Law
end OAI.NumberTheory.Langlands.BlochKato.SR.Pool
