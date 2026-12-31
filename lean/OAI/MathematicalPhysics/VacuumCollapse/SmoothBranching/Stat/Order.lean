module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.FreqBasic

/-!
# Standard orders of frequencies and costs

In many estimates in [V] D and related estimates, it is convenient to use
**standard** real numbers representing orders. Compute with these instead
of the actual frequencies and costs. The orders are exponents relative to
the large frequency.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra

variable [Freq]
local notation "N" => Freq.N

/-- A nominal magnitude of order `a`. -/
def Npow (a : ℝ) : Hy ℝ := N ^ a

/-- `x` has order `a`. We also require it to be positive. -/
structure HasOrder (x : Hy ℝ) (a : ℝ) : Prop where
  pos : Ev (0 < x)
  mag : x ≐ₛ Npow a

variable {x y : Hy ℝ} {a b : ℝ}

namespace Npow

theorem pos (a : ℝ) : Ev (0 < Npow a) :=
  Freq.huge.rpow_pos a

theorem tame (a : ℝ) : Tame (Npow a) :=
  Freq.tame.rpow_posBase Freq.huge.pos a

theorem order (a : ℝ) : HasOrder (Npow a) a :=
  ⟨pos a, ⟨.refl _, .refl _⟩⟩

theorem le_iff : Npow a ≲ₛ Npow b ↔ a ≤ b :=
  (Freq.huge.rpow_le_rpow (.const a) (.const b)).trans ev_const

theorem le (h : a ≤ b) : Npow a ≲ₛ Npow b :=
  le_iff.mpr h

theorem lt_iff : Npow a ≺ₛ Npow b ↔ a < b :=
  not_congr le_iff |>.trans not_le

theorem lt (h : a < b) : Npow a ≺ₛ Npow b :=
  lt_iff.mpr h

theorem zero [UIdx] : Npow 0 = 1 := Real.rpow_zero _

theorem one [UIdx] : Npow 1 = N := Real.rpow_one _

theorem add (a b : ℝ) : Ev (Npow (a + b) = Npow a * Npow b) :=
  Freq.huge.pos.mono fun h => Real.rpow_add h a b

theorem neg (a : ℝ) : Ev (Npow (-a) = (Npow a)⁻¹) :=
  Freq.huge.pos.mono fun h => Real.rpow_neg h.le a

theorem mul (a b : ℝ) : Ev (Npow (a * b) = Npow a ^ b) :=
  Freq.huge.pos.mono fun h => Real.rpow_mul h.le a b

end Npow

theorem Freq.order : HasOrder N 1 := by
  simpa only [Npow.one] using Npow.order 1

theorem Tame.exists_order (h : Tame x) (pos : Ev (0 < x)) : ∃ a, HasOrder x a := by
  obtain ⟨a, ha⟩ := h.exists_exponent
  exact ⟨a, pos, ha⟩

theorem Scale.exists_order (h : Scale x) : ∃ a, HasOrder x a :=
  h.tame.exists_order h.pos

theorem High.exists_order (h : High x) : ∃ a, HasOrder x a :=
  h.tame.exists_order h.pos

namespace HasOrder
open scoped Ultra.Grow

theorem one : HasOrder 1 0 := by
  simpa only [Npow.zero] using Npow.order 0

theorem of_same (h : HasOrder x a) (e : x ≐ₛ y) (pos : Ev (0 < y)) : HasOrder y a :=
  ⟨pos, e.2.trans h.mag.1, h.mag.2.trans e.1⟩

theorem of_eq (h : HasOrder x a) (e : Ev (x = y)) : HasOrder y a :=
  h.of_same (by ugrow [e]) ((h.pos.and e).mono fun he => he.2 ▸ he.1)

theorem congr (h : HasOrder x a) (e : a = b) : HasOrder x b := e ▸ h

theorem const (h : 0 < a) : HasOrder a 0 :=
  one.of_same (by ugrow [h]) (ev_const.mpr h)

theorem tame (h : HasOrder x a) : Tame x :=
  (Npow.tame a).of_same h.mag.symm

theorem le_iff (hx : HasOrder x a) (hy : HasOrder y b) :
    x ≲ₛ y ↔ a ≤ b :=
  ⟨fun h => Npow.le_iff.mp (hx.mag.2.trans (h.trans hy.mag.1)),
   fun h => hx.mag.1.trans ((Npow.le h).trans hy.mag.2)⟩

theorem le (hx : HasOrder x a) (hy : HasOrder y b) (h : a ≤ b) : x ≲ₛ y :=
  (hx.le_iff hy).mpr h

theorem lt_iff (hx : HasOrder x a) (hy : HasOrder y b) :
    x ≺ₛ y ↔ a < b :=
  (not_congr (hy.le_iff hx)).trans not_le

theorem lt (hx : HasOrder x a) (hy : HasOrder y b) (h : a < b) : x ≺ₛ y :=
  (hx.lt_iff hy).mpr h

theorem same_iff (hx : HasOrder x a) (hy : HasOrder y b) :
    x ≐ₛ y ↔ a = b :=
  (and_congr (hx.le_iff hy) (hy.le_iff hx)).trans le_antisymm_iff.symm

theorem same (hx : HasOrder x a) (hy : HasOrder y b) (h : a = b) : x ≐ₛ y :=
  (hx.same_iff hy).mpr h

theorem of_le (hx : HasOrder x a) (hy : HasOrder y b) (h : Ev (x ≤ y)) : a ≤ b :=
  (hx.le_iff hy).mp (by ugrow [hx.pos, h])

theorem uniq (hx : HasOrder x a) (hy : HasOrder x b) : a = b :=
  (hx.same_iff hy).mp ⟨.refl _, .refl _⟩

theorem mul (hx : HasOrder x a) (hy : HasOrder y b) : HasOrder (x * y) (a + b) :=
  ⟨(hx.pos.and hy.pos).mono fun h => mul_pos h.1 h.2,
    by fgrow [hx.mag, hy.mag, Npow.add a b]⟩

theorem inv (h : HasOrder x a) : HasOrder x⁻¹ (-a) :=
  ⟨h.pos.mono inv_pos.mpr, by fgrow [h.mag, Npow.neg a]⟩

theorem div (hx : HasOrder x a) (hy : HasOrder y b) : HasOrder (x / y) (a - b) := by
  simpa only [div_eq_mul_inv, sub_eq_add_neg] using hx.mul hy.inv

theorem rpow (h : HasOrder x a) (b : ℝ) : HasOrder (x ^ b) (a * b) := by
  refine ⟨h.pos.mono (fun h => Real.rpow_pos_of_pos h _), ?_⟩
  have powers : subpow.StdPowers 0 := Budget.subpow_powers _ _
  have e := h.mag.rpow powers (.const b) h.pos (Npow.pos a)
  fgrow [e, Npow.mul a b]

theorem pow (h : HasOrder x a) (n : ℕ) : HasOrder (x ^ n) (a * n) := by
  simpa only [Real.rpow_natCast] using h.rpow n

theorem sqrt (h : HasOrder x a) : HasOrder (Real.sqrt x) (a / 2) := by
  simpa only [Real.sqrt_eq_rpow, mul_one_div] using h.rpow (1 / 2)

theorem min (hx : HasOrder x a) (hy : HasOrder y b) :
    HasOrder (min x y) (min a b) := by
  rcases ev_or.mp (show Ev (x ≤ y ∨ y ≤ x) from .of_forall (le_total ..)) with h | h
  · rw [min_eq_left (hx.of_le hy h)]
    exact hx.of_eq (h.mono fun h => (min_eq_left h).symm)
  · rw [min_eq_right (hy.of_le hx h)]
    exact hy.of_eq (h.mono fun h => (min_eq_right h).symm)

theorem max (hx : HasOrder x a) (hy : HasOrder y b) :
    HasOrder (max x y) (max a b) := by
  rcases ev_or.mp (show Ev (x ≤ y ∨ y ≤ x) from .of_forall (le_total ..)) with h | h
  · rw [max_eq_right (hx.of_le hy h)]
    exact hy.of_eq (h.mono fun h => (max_eq_right h).symm)
  · rw [max_eq_left (hy.of_le hx h)]
    exact hx.of_eq (h.mono fun h => (max_eq_left h).symm)

theorem add (hx : HasOrder x a) (hy : HasOrder y b) :
    HasOrder (x + y) (Max.max a b) := by
  refine (hx.max hy).of_same ?_ ((hx.pos.and hy.pos).mono fun h => add_pos h.1 h.2)
  have hx' : Ev (x ≤ Max.max x y) := .of_forall (le_max_left ..)
  have hy' : Ev (y ≤ Max.max x y) := .of_forall (le_max_right ..)
  have le : Ev (Max.max x y ≤ x + y) :=
    (hx.pos.and hy.pos).mono fun h =>
      max_le (le_add_of_nonneg_right h.2.le) (le_add_of_nonneg_left h.1.le)
  fgrow [hx.pos, hy.pos, hx', hy', le]

private theorem top : HasOrder (N ^ 10) 10 := by
  simpa only [Nat.cast_ofNat, one_mul] using Freq.order.pow 10

theorem scale (h : HasOrder x a) (lo : 0 ≤ a) (hi : a ≤ 10) : Scale x :=
  ⟨h.pos, one.le h lo, h.le top hi⟩

theorem scale_iff (h : HasOrder x a) : Scale x ↔ 0 ≤ a ∧ a ≤ 10 :=
  ⟨fun s => ⟨(one.le_iff h).mp s.lower, (h.le_iff top).mp s.upper⟩, fun s => h.scale s.1 s.2⟩

theorem high (h : HasOrder x a) (lo : 0 < a) (hi : a ≤ 10) : High x :=
  ⟨h.pos, one.lt h lo, h.le top hi⟩

theorem high_iff (h : HasOrder x a) : High x ↔ 0 < a ∧ a ≤ 10 :=
  ⟨fun s => ⟨(one.lt_iff h).mp s.large, (h.le_iff top).mp s.upper⟩, fun s => h.high s.1 s.2⟩

end HasOrder

theorem Npow.scale (lo : 0 ≤ a) (hi : a ≤ 10) : Scale (Npow a) := (order a).scale lo hi

theorem Npow.high (lo : 0 < a) (hi : a ≤ 10) : High (Npow a) := (order a).high lo hi

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
