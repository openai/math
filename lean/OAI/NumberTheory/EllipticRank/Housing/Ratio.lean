module

public import OAI.NumberTheory.RankCircuits.Cash.L

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

/-- One-sided logarithmic comparison for nonnegative reals. -/
structure Up (a x y : ℝ) : Prop where
  left : 0 ≤ x
  bound : x ≤ Real.exp a * y

/-- Two-sided logarithmic comparison. -/
structure Close (a x y : ℝ) : Prop where
  up : Up a x y
  down : Up a y x

variable {a b x y z x' y' : ℝ}

namespace Up

theorem right (h : Up a x y) : 0 ≤ y :=
  nonneg_of_mul_nonneg_right (h.left.trans h.bound) (Real.exp_pos _)

theorem lower (h : Up a x y) : (1 - a) * x ≤ y := by
  calc
    _ ≤ Real.exp (-a) * x :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-a)]) h.left
    _ ≤ _ := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      exact h.bound

theorem upper (h : Up a x y) (hb : 0 ≤ b) (hb' : b ≤ 1) (ha : a ≤ b/2) :
    x ≤ (1 + b) * y := by
  have : 1 ≤ (1+b)*(1-a) := by cash
  cash [h.lower, h.left]

theorem widen (h : Up a x y) (hab : a ≤ b) : Up b x y :=
  ⟨h.left, h.bound.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) h.right)⟩

theorem of_le (hx : 0 ≤ x) (hle : x ≤ y) : Up 0 x y :=
  ⟨hx, by simpa⟩

theorem of_linear (hx : 0 ≤ x) (hy : 0 ≤ y) (hle : x ≤ (1+a)*y) : Up a x y :=
  ⟨hx, hle.trans (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp a]) hy)⟩

theorem refl (hx : 0 ≤ x) : Up 0 x x := of_le hx le_rfl

theorem trans (h : Up a x y) (g : Up b y z) : Up (a+b) x z :=
  ⟨h.left, by
    rw [Real.exp_add, mul_assoc]
    exact h.bound.trans (mul_le_mul_of_nonneg_left g.bound (Real.exp_pos _).le)⟩

theorem trans_le (h : Up a x y) (g : y ≤ z) : Up a x z :=
  add_zero a ▸ h.trans (of_le h.right g)

theorem of_left (h : Up a x y) (hx' : 0 ≤ x') (g : x' ≤ x) : Up a x' y :=
  ⟨hx', g.trans h.bound⟩

theorem mul (h : Up a x y) (g : Up b x' y') : Up (a+b) (x*x') (y*y') :=
  ⟨mul_nonneg h.left g.left, by
    rw [Real.exp_add, mul_mul_mul_comm]
    exact mul_le_mul h.bound g.bound g.left (h.left.trans h.bound)⟩

theorem mul_right (h : Up a x y) (hz : 0 ≤ z) : Up a (x*z) (y*z) :=
  add_zero a ▸ h.mul (refl hz)

theorem mul_left (h : Up a x y) (hz : 0 ≤ z) : Up a (z*x) (z*y) :=
  zero_add a ▸ (refl hz).mul h

theorem add (h : Up a x y) (g : Up a x' y') : Up a (x+x') (y+y') :=
  ⟨add_nonneg h.left g.left, by rw [mul_add]; exact add_le_add h.bound g.bound⟩

theorem pow (h : Up a x y) (n : ℕ) : Up (n*a) (x^n) (y^n) :=
  ⟨pow_nonneg h.left _, by
    rw [Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ h.left h.bound n⟩

theorem pos (h : Up a x y) (hx : 0 < x) : 0 < y :=
  pos_of_mul_pos_right (hx.trans_le h.bound) (Real.exp_pos _).le

theorem inv (h : Up a x y) (hx : 0 < x) : Up a y⁻¹ x⁻¹ :=
  ⟨inv_nonneg.mpr h.right, by
    rw [← div_eq_mul_inv, le_div_iff₀ hx, inv_mul_le_iff₀ (h.pos hx), mul_comm]
    exact h.bound⟩

theorem sum {ι : Type*} {s : Finset ι} {f g : ι → ℝ} (h : ∀ i ∈ s, Up a (f i) (g i)) :
    Up a (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  ⟨Finset.sum_nonneg fun i hi => (h i hi).left, by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (h i hi).bound⟩

end Up

namespace Close

theorem refl (hx : 0 ≤ x) : Close 0 x x := ⟨.refl hx, .refl hx⟩

theorem symm (h : Close a x y) : Close a y x := ⟨h.down, h.up⟩

theorem trans (h : Close a x y) (g : Close b y z) : Close (a+b) x z :=
  ⟨h.up.trans g.up, by rw [add_comm]; exact g.down.trans h.down⟩

theorem widen (h : Close a x y) (hab : a ≤ b) : Close b x y :=
  ⟨h.up.widen hab, h.down.widen hab⟩

theorem of_abs (hy : 0 ≤ y) (ha : 0 ≤ a) (ha' : a ≤ 1) (h : |x-y| ≤ a/2*y) :
    Close a x y := by
  have : y/2 ≤ x := by cash
  exact ⟨.of_linear (by cash) hy (by cash), .of_linear hy (by cash) (by cash)⟩

theorem of_unit (ha : a ≤ 1) (h : |x-1| ≤ a/2) : Close a x 1 :=
  of_abs zero_le_one (by cash) ha (by simpa)

theorem abs (h : Close a x y) (hb : 0 ≤ b) (hb' : b ≤ 1) (ha : a ≤ b/2) :
    |x-y| ≤ b*y := by
  cash [h.up.upper hb hb' ha, (h.down.widen (show a ≤ b by cash)).lower]

theorem mul (h : Close a x y) (g : Close b x' y') : Close (a+b) (x*x') (y*y') :=
  ⟨h.up.mul g.up, h.down.mul g.down⟩

theorem mul_right (h : Close a x y) (hz : 0 ≤ z) : Close a (x*z) (y*z) :=
  ⟨h.up.mul_right hz, h.down.mul_right hz⟩

theorem mul_left (h : Close a x y) (hz : 0 ≤ z) : Close a (z*x) (z*y) :=
  ⟨h.up.mul_left hz, h.down.mul_left hz⟩

theorem pow (h : Close a x y) (n : ℕ) : Close (n*a) (x^n) (y^n) :=
  ⟨h.up.pow n, h.down.pow n⟩

theorem inv (h : Close a x y) : Close a x⁻¹ y⁻¹ := by
  rcases h.up.left.eq_or_lt with hx | hx
  · have hy : 0 = y :=
      h.down.left.antisymm (by simpa [←hx] using h.down.bound)
    rw [←hx, ←hy, inv_zero]
    exact ⟨⟨le_rfl, by simp⟩, ⟨le_rfl, by simp⟩⟩
  exact ⟨h.down.inv (h.up.pos hx), h.up.inv hx⟩

theorem div (h : Close a x y) (g : Close b x' y') : Close (a+b) (x/x') (y/y') := by
  simpa only [div_eq_mul_inv] using h.mul g.inv

theorem sum {ι : Type*} {s : Finset ι} {f g : ι → ℝ} (h : ∀ i ∈ s, Close a (f i) (g i)) :
    Close a (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  ⟨.sum fun i hi => (h i hi).up, .sum fun i hi => (h i hi).down⟩

end Close
end OAI.NumberTheory.EllipticRank.Housing
