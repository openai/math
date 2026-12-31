module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Grid
public import Mathlib.Analysis.Complex.Basic

/-!
# Dither specification

This is the interface between digital printing and analytic decoding.
See Cp5; here the witness is a shape with vanishing low moments applied
to a bounded residual, up to a small error. We use stride four and
carrier frequency 1/4.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code

set_option autoImplicit false

@[expose] public section

noncomputable section

def density (i : ℤ) (z : ℂ) : ℝ :=
  1 / 2 + 2 * (0.01 * (-Complex.I) ^ i * z).re

/-- A finite shape. Only entries `c j` with `j < n` are used. -/
structure FilterShape where
  n : ℕ
  c : ℕ → ℝ

namespace FilterShape

variable (s : FilterShape)

/-- Vanishing moments up to (but not including) order `r`. -/
def Order (r : ℕ) : Prop :=
  ∀ k : ℕ, k < r → ∑ j ∈ Finset.range s.n, s.c j * (j : ℝ) ^ k = 0

/-- Dither specification at one year for one issued spectrum. -/
def Good (x : Grid) (y : ℕ) (ε : ℝ) (g : ℝ → ℂ) (bits : ℤ → Bool) : Prop :=
  ∃ e : ℤ → ℝ, (∀ i, |e i| ≤ 1) ∧
    ∀ i : ℤ, 0 ≤ i → i < x.count y →
      |(bits i).toNat - density i (g (x.point y i)) -
        ∑ j ∈ Finset.range s.n, s.c j * e (i - 4 * j)| ≤ ε

end FilterShape

lemma density_bound (i) {z : ℂ} (hz : ‖z‖ ≤ 2) : |density i z - 1 / 2| ≤ 0.04 := by
  rw [density, add_sub_cancel_left, abs_mul, abs_of_pos zero_lt_two]
  calc
    _ ≤ 2 * ‖(0.01 : ℂ) * (-Complex.I) ^ i * z‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) zero_le_two
    _ = 2 * (0.01 * ‖z‖) := by
      rw [norm_mul, norm_mul, norm_zpow, norm_neg, Complex.norm_I, one_zpow, mul_one]
      norm_num
    _ ≤ 2 * (0.01 * 2) := by gcongr
    _ = _ := by norm_num

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code
