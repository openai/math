module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.NeckDefs

/-! ## Polar charts

North pole `Geometry.Neck.north` has last coordinate = 1;
the chart index `true` means north, `false` south.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Toll

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching
open scoped ContDiff

/-- Sign of a pole. -/
def mark : Bool → ℝ
  | true => 1
  | false => -1

/-- Hemisphere coordinates. -/
def capP (p : Bool) (x : V 2) : V 3 :=
  ![x 0, x 1, if p then √ (1 - x ⬝ᵥ x) else -√ (1 - x ⬝ᵥ x)]

def row : V 3 →L[ℝ] V 2 :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj i.castSucc)

variable (p : Bool)

@[simp] lemma mark_true : mark true = 1 := rfl
@[simp] lemma mark_false : mark false = -1 := rfl
@[simp] lemma mark_abs : |mark p| = 1 := by cases p <;> simp
@[simp] lemma mark_mul : mark p * mark p = 1 := by cases p <;> simp
@[simp] lemma mark_sq : mark p ^ 2 = 1 := by rw [sq, mark_mul]

lemma capP_eq (x : V 2) : capP p x = ![x 0, x 1, mark p * √ (1 - x ⬝ᵥ x)] := by
  cases p <;> simp [capP]

lemma capP_last (x : V 2) : capP p x 2 = mark p * √ (1 - x ⬝ᵥ x) := by rw [capP_eq]; rfl
lemma row_apply (x : V 3) (i) : row x i = x i.castSucc := rfl

lemma row_capP (x : V 2) : row (capP p x) = x := by
  ext i
  fin_cases i <;> rfl

lemma vec_row (x : V 3) : ![row x 0, row x 1, x 2] = x := by
  ext i
  fin_cases i <;> rfl

lemma square (x : V 3) :
    x ⬝ᵥ x = row x ⬝ᵥ row x + (x 2)^2 := by
  rw [sq]
  exact Fin.sum_univ_castSucc _

variable {x : V 2}

lemma rad_capP (h : rad x ≤ 1) : rad (capP p x) = 1 := by
  have : x ⬝ᵥ x ≤ 1 := by
    rw [← rad_sq]; exact pow_le_one₀ (rad_nonneg x) h
  rw [rad_eq_one, square, row_capP, capP_last, mul_pow, mark_sq, one_mul,
    Real.sq_sqrt (sub_nonneg.mpr this)]
  exact add_sub_cancel ..

lemma capP_row {x : V 3} (h : rad x = 1) (h₂ : 0 ≤ mark p * x 2) : capP p (row x) = x := by
  have e : (x 2)^2 = (mark p * x 2)^2 := by rw [mul_pow, mark_sq, one_mul]
  rw [capP_eq, ← rad_eq_one.mp h, square, add_sub_cancel_left, e,
    Real.sqrt_sq h₂, ← mul_assoc, mark_mul, one_mul, vec_row]

private lemma pos (h : rad x < 1) : 0 < 1 - x ⬝ᵥ x := by
  rw [sub_pos, ← rad_sq]
  exact pow_lt_one₀ (rad_nonneg x) h (by decide)

lemma capP_pos (h : rad x < 1) : 0 < mark p * capP p x 2 := by
  rw [capP_last, ← mul_assoc, mark_mul, one_mul]
  exact Real.sqrt_pos.mpr (pos h)

lemma cd_capP (h : rad x < 1) : ContDiffAt ℝ ∞ (capP p) x := by
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i
  · exact (contDiff_apply ℝ ℝ 0).contDiffAt
  · exact (contDiff_apply ℝ ℝ 1).contDiffAt
  have hs : ContDiffAt ℝ ∞ (fun x => x ⬝ᵥ x) x := by
    simp_rw [← rad_sq]
    exact contDiff_sq_rad.contDiffAt
  change ContDiffAt ℝ ∞ (fun y => capP p y 2) x
  simp_rw [capP_last]
  exact contDiffAt_const.mul ((contDiffAt_const.sub hs).sqrt (pos h).ne')

lemma rad_row_lt' {x : V 3} (h : rad x = 1) (h₂ : x 2 ≠ 0) : rad (row x) < 1 := by
  refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
  rw [one_pow, rad_sq, ← rad_eq_one.mp h, square x]
  exact lt_add_of_pos_right _ (sq_pos_of_ne_zero h₂)

open SmoothBranching.Geometry.Neck

lemma capP_zero : capP p 0 = mark p • north := by
  ext i
  fin_cases i <;> simp [capP_eq, north]

lemma capP_north : capP true 0 = north := by rw [capP_zero, mark_true, one_smul]

lemma row_north : row north = 0 := by rw [← capP_north, row_capP]

lemma cd_rad_pow {n d : ℕ} (he : Even d) {k : ℕ∞ω} :
    ContDiff ℝ k (fun x : V n => rad x ^ d) := by
  obtain ⟨i, rfl⟩ := he.two_dvd
  simp_rw [pow_mul]
  exact contDiff_sq_rad.pow i

/-- Northern chart (=`capP true`). -/
def cap (x : V 2) : V 3 :=
  ![x 0, x 1, √ (1 - x ⬝ᵥ x)]

lemma cap_last (x : V 2) : cap x 2 = √ (1 - x ⬝ᵥ x) := rfl
lemma row_cap (x : V 2) : row (cap x) = x := row_capP true x
lemma rad_cap (h : rad x ≤ 1) : rad (cap x) = 1 := rad_capP true h
lemma cd_cap (h : rad x < 1) : ContDiffAt ℝ ∞ cap x := cd_capP true h
lemma cap_zero : cap 0 = north := capP_north

lemma cap_pos (h : rad x < 1) : 0 < cap x 2 :=
  Real.sqrt_pos.mpr (pos h)

lemma cap_row {x : V 3} (h : rad x = 1) (h₂ : 0 ≤ x 2) : cap (row x) = x :=
  capP_row true h (by simpa)

lemma rad_row_lt {x : V 3} (h : rad x = 1) (h₂ : 0 < x 2) : rad (row x) < 1 :=
  rad_row_lt' h h₂.ne'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Toll
