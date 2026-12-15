module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Eisenstein integers

Realized as `QuadraticAlgebra ℤ (-1) (-1)`, for elementary descents.
We supply a Euclidean domain structure (in particular PID, UFD)
and describe the units. Compare the Gaussian instance and the more general
number field PID results in Mathlib.
-/

@[expose] public section

namespace OAI.NumberTheory.Beal

/-- The Eisenstein integers in basis `1, ω` where `ω ^ 2 + ω + 1 = 0`. -/
abbrev Eisenstein := QuadraticAlgebra ℤ (-1) (-1)

namespace Eisenstein

open QuadraticAlgebra

variable {z : Eisenstein}

/-- The element `1 + 2ω`, squaring to `-3`. -/
def sqrtm3 : Eisenstein := ⟨1, 2⟩

theorem sqrtm3_sq : sqrtm3 ^ 2 = -3 := by decide
theorem sqrtm3_ne_zero : sqrtm3 ≠ 0 := by decide
theorem sqrtm3_norm : sqrtm3.norm = 3 := by decide
theorem sqrtm3_star : star sqrtm3 = - sqrtm3 := by decide
theorem omega_cube : (ω : Eisenstein) ^ 3 = 1 := by decide
theorem omega_sq : (ω : Eisenstein) ^ 2 = -1 - ω := by decide

theorem norm_nonneg (z : Eisenstein) : 0 ≤ z.norm := by
  rw [norm_def]
  nlinarith [sq_nonneg (z.re - z.im)]

theorem norm_pos (hz : z ≠ 0) : 0 < z.norm := by
  contrapose! hz
  rw [norm_def] at hz
  have h : z.re ^ 2 + z.im ^ 2 = 0 := by nlinarith [sq_nonneg (z.re - z.im)]
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff] at h
  exact QuadraticAlgebra.ext h.1 h.2

theorem cast_norm (z : Eisenstein) : (z.norm : Eisenstein) = z * star z :=
  z.algebraMap_norm_eq_mul_star

/-- Coordinatewise floor division of `a * star b` by the norm of `b`. -/
def quo (a b : Eisenstein) : Eisenstein :=
  ⟨(a * star b).re / b.norm, (a * star b).im / b.norm⟩

theorem rem_lt (a b : Eisenstein) (hb : b ≠ 0) :
    (a - b * quo a b).norm < b.norm := by
  have hp := norm_pos hb
  apply lt_of_mul_lt_mul_right _ hp.le
  conv_lhs => rhs; rw [← norm_star b]
  rw [← map_mul]
  have hre : (a - b * quo a b) * star b =
      ⟨(a * star b).re % b.norm, (a * star b).im % b.norm⟩ := by
    rw [sub_mul, mul_right_comm, ← cast_norm]
    ext <;> simp [quo, Int.emod_def]
  rw [hre, norm_def]
  generalize a * star b = u
  change u.re % b.norm * _ + -1 * _ * _ - -1 * _ * _ < _
  have hl := Int.emod_nonneg u.re hp.ne'
  have hr := Int.emod_nonneg u.im hp.ne'
  have hlo := Int.emod_lt_of_pos u.re hp
  have hro := Int.emod_lt_of_pos u.im hp
  rcases le_total (u.re % b.norm) (u.im % b.norm) with h|h <;> nlinarith

instance : EuclideanDomain Eisenstein where
  quotient := quo
  quotient_zero _ := by simp [quo]; rfl
  remainder a b := a - b * quo a b
  quotient_mul_add_remainder_eq _ _ := by abel
  r a b := a.norm.toNat < b.norm.toNat
  r_wellFounded := (measure _).wf
  remainder_lt a b hb := (Int.toNat_lt_toNat (norm_pos hb)).mpr (rem_lt a b hb)
  mul_left_not_lt a b hb := by
    rw [map_mul, not_lt]
    exact Int.toNat_le_toNat (by nlinarith [norm_nonneg a, norm_pos hb])

theorem isUnit_iff : IsUnit z ↔ z.norm = 1 := by
  rw [isUnit_iff_norm_isUnit, Int.isUnit_iff]
  have := norm_nonneg z
  omega

theorem unit_cases (hz : IsUnit z) :
    z = 1 ∨ z = -1 ∨ z = ω ∨ z = -ω ∨ z = ω ^ 2 ∨ z = -ω ^ 2 := by
  rcases z with ⟨x,y⟩
  rw [isUnit_iff, norm_def] at hz
  change x*x + -1*x*y - -1*y*y = 1 at hz
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (x-y), sq_nonneg y, sq_nonneg x]
  have hy : -1 ≤ y ∧ y ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (x-y), sq_nonneg y, sq_nonneg x]
  obtain ⟨lx, ux⟩ := hx
  obtain ⟨ly, uy⟩ := hy
  interval_cases x <;> interval_cases y <;> revert hz <;> decide

theorem unit_cube (hz : IsUnit z) : z ^ 3 = 1 ∨ z ^ 3 = -1 := by
  rcases unit_cases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem omega_unit : IsUnit (ω : Eisenstein) := isUnit_iff.mpr (by decide)

end Eisenstein
end OAI.NumberTheory.Beal
