module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.WithTop

public section
noncomputable section

open scoped ENNReal
namespace WithTop

/-- Positive part of a fee. -/
@[expose] def toENNReal (f : WithTop ℝ) : ℝ≥0∞ := recTopCoe ∞ ENNReal.ofReal f

variable {x y : WithTop ℝ}

@[simp] theorem toENNReal_top : toENNReal ⊤ = ∞ := rfl

@[simp] theorem toENNReal_coe (r : ℝ) : toENNReal ↑r = ENNReal.ofReal r := rfl

@[simp] theorem toENNReal_zero : toENNReal 0 = 0 :=
  toENNReal_coe 0 |>.trans ENNReal.ofReal_zero

@[simp] theorem toENNReal_one : toENNReal 1 = 1 :=
  toENNReal_coe 1 |>.trans ENNReal.ofReal_one

@[simp] theorem toENNReal_eq_top : x.toENNReal = ∞ ↔ x = ⊤ := by
  induction x <;> simp

@[simp] theorem toENNReal_lt_top : x.toENNReal < ∞ ↔ x < ⊤ := by
  simp only [lt_top_iff_ne_top, ne_eq, toENNReal_eq_top]

theorem toENNReal_mono : Monotone toENNReal := by
  intro x y h
  induction x <;> induction y <;> simp at h ⊢
  exact ENNReal.ofReal_le_ofReal h

theorem toENNReal_le_toENNReal (hy : 0 ≤ y) :
    x.toENNReal ≤ y.toENNReal ↔ x ≤ y := by
  induction x <;> induction y <;> simp
  exact ENNReal.ofReal_le_ofReal_iff (coe_nonneg.mp hy)

theorem toENNReal_le_ofReal {r : ℝ} (hr : 0 ≤ r) :
    x.toENNReal ≤ ENNReal.ofReal r ↔ x ≤ ↑r :=
  toENNReal_le_toENNReal (coe_nonneg.mpr hr)

@[simp] theorem toENNReal_eq_zero : x.toENNReal = 0 ↔ x ≤ 0 := by
  rw [← nonpos_iff_eq_zero, ← toENNReal_zero, toENNReal_le_toENNReal le_rfl]

@[simp] theorem toENNReal_pos : 0 < x.toENNReal ↔ 0 < x := by
  simp [← not_le]

theorem toENNReal_add_le :
    (x + y).toENNReal ≤ x.toENNReal + y.toENNReal := by
  induction x <;> induction y <;> simp
  exact ENNReal.ofReal_add_le

theorem toENNReal_add (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y).toENNReal = x.toENNReal + y.toENNReal := by
  induction x <;> induction y <;> simp
  exact ENNReal.ofReal_add (coe_nonneg.mp hx) (coe_nonneg.mp hy)

theorem toENNReal_coe_mul {r : ℝ} (hr : 0 ≤ r) :
    (↑r * x).toENNReal = ENNReal.ofReal r * x.toENNReal := by
  rcases hr.eq_or_lt with h|h
  · subst r; simp
  induction x with
  | top =>
    rw [mul_top (coe_pos.mpr h).ne', toENNReal_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr h).ne']
  | coe x =>
    rw [← coe_mul, toENNReal_coe, toENNReal_coe, ENNReal.ofReal_mul hr]

theorem toENNReal_mul_coe {r : ℝ} (hr : 0 ≤ r) :
    (x * ↑r).toENNReal = x.toENNReal * ENNReal.ofReal r := by
  rw [mul_comm, toENNReal_coe_mul hr, mul_comm]

theorem toENNReal_sum_le {ι : Type*} (s : Finset ι) (f : ι → WithTop ℝ) :
    (∑ i ∈ s, f i).toENNReal ≤ ∑ i ∈ s, (f i).toENNReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact toENNReal_add_le.trans (add_le_add le_rfl ih)

theorem toENNReal_surjective : Function.Surjective toENNReal := by
  intro z
  by_cases h : z = ∞
  · exact ⟨⊤, h.symm⟩
  · exact ⟨↑z.toReal, ENNReal.ofReal_toReal h⟩

theorem continuous_toENNReal : Continuous toENNReal :=
  toENNReal_mono.continuous_of_surjective toENNReal_surjective

end WithTop
