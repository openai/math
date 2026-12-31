module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.Linarith

/-!
# A single yardstick for quantitative estimates

Everything here is elementary. We use an explicit scale rather than O or
a filter, to keep the regimes of validity transparent across the pump API.
If `s : Scale`, write `s n` for the nth power of its base (`s 0 = 1`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

structure Scale where
  base : ℝ
  big : 100 ≤ base

namespace Scale
variable (s : Scale)

/-- Positive budget at each exponent. -/
def pow (n : ℤ) := s.base ^ n

instance : CoeFun Scale (fun _ => ℤ → ℝ) := ⟨pow⟩

/-- A nonnegative cost bounded by the budget. -/
structure Cap (n : ℤ) (x : ℝ) : Prop where
  nonneg : 0 ≤ x
  le : x ≤ s n

theorem base_pos : 0 < s.base := by linarith [s.big]

theorem pos (n) : 0 < s n := zpow_pos s.base_pos _

theorem nn (n) : 0 ≤ s n := (s.pos n).le

theorem zero : s 0 = 1 := zpow_zero _

theorem one : s 1 = s.base := zpow_one _

theorem hundred : 100 ≤ s 1 := s.one.symm ▸ s.big

theorem mul (n m) : s n * s m = s (n+m) := (zpow_add₀ s.base_pos.ne' ..).symm

theorem inv (n) : (s n)⁻¹ = s (-n) := (zpow_neg ..).symm

theorem div (n m) : s n / s m = s (n-m) := by rw [div_eq_mul_inv,s.inv,s.mul,sub_eq_add_neg]

theorem sq (n) : s n ^ 2 = s (n+n) := by rw [pow_two,s.mul]

theorem mono {n m} (h : n ≤ m := by decide) : s n ≤ s m :=
  zpow_right_mono₀ (by linarith [s.big]) h

theorem cap (n) : s.Cap n (s n) := ⟨s.nn _,le_rfl⟩

theorem const (x : ℝ) (h : 0 ≤ x := by norm_num) (h' : x ≤ 100 := by norm_num) :
    s.Cap 1 x := ⟨h,h'.trans s.hundred⟩

theorem two : s.Cap 1 2 := s.const 2

variable {s} {x y : ℝ} {n m : ℤ}

namespace Cap

theorem atMost (h : s.Cap n x) (m) (w : n ≤ m := by decide) : x ≤ s m :=
  h.le.trans (s.mono w)

theorem widen (h : s.Cap n x) (m) (w : n ≤ m := by decide) : s.Cap m x :=
  ⟨h.nonneg,h.atMost _ w⟩

theorem lower (h : s.Cap n x) (e : y ≤ x) (g : 0 ≤ y) : s.Cap n y :=
  ⟨g,e.trans h.le⟩

theorem mul (h : s.Cap n x) (g : s.Cap m y) : s.Cap (n+m) (x*y) :=
  ⟨mul_nonneg h.nonneg g.nonneg,
    (mul_le_mul h.le g.le g.nonneg (s.nn _)).trans_eq (s.mul ..)⟩

theorem add (h : s.Cap n x) (g : s.Cap m y) : s.Cap (1+max n m) (x+y) := by
  refine ⟨add_nonneg h.nonneg g.nonneg,
    (add_le_add (h.atMost _ (le_max_left _ m)) (g.atMost _ (le_max_right n m))).trans ?_⟩
  rw [← two_mul]
  exact (s.two.mul (s.cap _)).le

theorem sq (h : s.Cap n x) : s.Cap (n+n) (x^2) := pow_two x ▸ h.mul h

theorem half (h : s.Cap n x) : s.Cap n (x/2) :=
  h.lower (half_le_self h.nonneg) (by linarith [h.nonneg])

theorem div (h : s.Cap n x) (m : ℤ) (g : s m ≤ y) : s.Cap (n-m) (x/y) := by
  refine ⟨div_nonneg h.nonneg ((s.nn m).trans g), ?_⟩
  rw [← s.div]
  exact div_le_div₀ (s.nn _) h.le (s.pos _) g

end Cap

variable (s)

/-- Given a lower bound on a multiplier, cancel it to estimate
a (not necessarily positive) value. -/
theorem peel (w : s n ≤ y) (e : y * x ≤ s m) (k)
    (d : m ≤ n + k := by decide) : x ≤ s k := by
  apply le_of_mul_le_mul_left _ ((s.pos n).trans_le w)
  refine (e.trans (s.mono d)).trans ?_
  rw [← s.mul]
  exact mul_le_mul_of_nonneg_right w (s.nn _)

theorem sqrt_le (h : x^2 ≤ s n) (m) (d : n ≤ m + m := by decide) : x ≤ s m :=
  le_of_sq_le_sq (by rw [s.sq]; exact h.trans (s.mono d)) (s.nn _)

end Scale
end OAI.NumberTheory.Langlands.BlochKato.Pump
