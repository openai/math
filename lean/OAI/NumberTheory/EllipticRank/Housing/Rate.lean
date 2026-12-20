module

public import OAI.NumberTheory.EllipticRank.Housing.Ratio

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

variable {a x y z w : ℝ}

namespace Close

theorem coarse (h : Close a x y) (ha : a ≤ 1/2) :
    y/2 ≤ x ∧ x ≤ 2*y := by
  have := (h.down.widen ha).lower
  have := (h.up.widen ha).lower
  constructor <;> cash

theorem div_left (h : Close a x y) (hz : 0 ≤ z) : Close a (z/x) (z/y) := by
  simp only [div_eq_mul_inv]
  exact h.inv.mul_left hz

theorem div_right (h : Close a x y) (hz : 0 ≤ z) : Close a (x/z) (y/z) := by
  simp only [div_eq_mul_inv]
  exact h.mul_right (inv_nonneg.mpr hz)

theorem floor (hx : 0 ≤ x) (ha : a ≤ 1) (h : 1 ≤ a/2*x) : Close a (⌊x⌋₊ : ℝ) x := by
  apply of_abs hx (by cash) ha
  cash [Nat.floor_le hx,Nat.sub_one_lt_floor x]

theorem ceil (hx : 0 ≤ x) (ha : a ≤ 1) (h : 1 ≤ a/2*x) : Close a (⌈x⌉₊ : ℝ) x := by
  apply of_abs hx (by cash) ha
  cash [Nat.le_ceil x,Nat.ceil_lt_add_one hx]

end Close

/-- Syntax for a coarse pair of bounds, e.g. for lcash triggers. -/
scoped macro:max "factor2 " x:term:max y:term:max : term =>
  `(($y : ℝ) / 2 ≤ ($x : ℝ) ∧ ($x : ℝ) ≤ 2 * ($y : ℝ))

end OAI.NumberTheory.EllipticRank.Housing
