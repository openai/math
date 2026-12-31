module

public import Mathlib.Analysis.Asymptotics.Ring
public import Mathlib.Analysis.Asymptotics.Arith
public import Mathlib.Analysis.Asymptotics.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Asymptotic comparisons in the ultrapower

Open `Ultra`. Arguments to `≲`, `≺`, `≺₀`, `≐` are of type
`Hy ℝ`, so Lean inserts an implicit index lambda for *each* argument.
For example, if `x y z : Hy ℝ`, write `x*y ≲ z`, `x ≺ 1`.

Quick reference:

* From `h : x ≲ y`, `obtain ⟨C, hC, h⟩ := h` gives a positive standard
  constant. Constructors: `.of_at`, `.of_abs_le`, `.of_le`, `.of_ev_eq`.
* `h : x ≐ y` means both `x ≲ y` and `y ≲ x`, projected by `h.1`, `h.2`.
* From `h : x ≺ y`, use `h.lt` (strict abs comparison),
  `h.nz` (`y ≠ 0`), `h.lt_mul hC`, `h.little`, `h.bound`.
  From `h : x ≺₀ y`, use `h hC`, `h.bound`, `h.strict hy`.
* `calc` works with all four relations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section

open Filter

open Asymptotics

/-- `x ≲ y`: bounded up to a standard constant (big O). -/
def Bound (x y : Hy ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ Ev (|x| ≤ C * |y|)

scoped infix:50 " ≲ " => Bound

/-- `x ≺ y`: strict version of `x ≲ y`. Never true if y = 0. -/
def StrictBound (x y : Hy ℝ) : Prop := ¬ y ≲ x

/-- `x ≺₀ y`: little o, like `≺` except when both zero. -/
def Little (x y : Hy ℝ) : Prop :=
  ∀ ⦃C : ℝ⦄, 0 < C → Ev (|x| ≤ C * |y|)

/-- `x ≐ y`: bounded either way up to standard constants. -/
def SameOrder (x y : Hy ℝ) : Prop := x ≲ y ∧ y ≲ x

scoped infix:50 " ≺ " => StrictBound
scoped infix:50 " ≺₀ " => Little
scoped infix:50 " ≐ " => SameOrder

variable {x y z w : Hy ℝ}

lemma bound_iff_isBigO : x ≲ y ↔ @x =O[uf] @y := by
  constructor
  · rintro ⟨C, -, h⟩
    exact IsBigO.of_bound C h
  · intro h
    obtain ⟨C, hC, h⟩ := h.exists_pos
    exact ⟨C, hC, h.bound⟩

lemma little_iff_isLittleO : x ≺₀ y ↔ @x =o[uf] @y :=
  (isLittleO_iff (f := @x) (g := @y) (l := uf)).symm

alias ⟨Bound.big, Bound.of_big⟩ := bound_iff_isBigO
alias ⟨Little.littleO, Little.of_littleO⟩ := little_iff_isLittleO

/-! ### Constructors, constants -/

lemma Bound.of_abs_le (h : Ev (|x| ≤ |y|)) : x ≲ y :=
  .of_big (IsBigO.of_bound' h)

lemma Bound.of_le (hx : Ev (0 ≤ x)) (h : Ev (x ≤ y)) : x ≲ y := by
  apply Bound.of_abs_le
  filter_upwards [hx, h] with i hx h
  exact (abs_of_nonneg hx).le.trans (h.trans (le_abs_self _))

lemma Bound.of_ev_eq (h : Ev (x = y)) : x ≲ y :=
  .of_big (EventuallyEq.isBigO h)

lemma Bound.of_at (C : ℝ) (h : Ev (|x| ≤ C * |y|)) : x ≲ y :=
  .of_big (IsBigO.of_bound C h)

@[refl] lemma Bound.refl (x : Hy ℝ) : x ≲ x :=
  .of_big (isBigO_refl _ _)

lemma Bound.rfl : x ≲ x := .refl _

lemma Bound.const (c : ℝ) : c ≲ 1 :=
  .of_big (isBigO_const_const _ one_ne_zero _)

lemma Bound.zero : 0 ≲ y :=
  .of_big (isBigO_zero _ _)

lemma Little.zero : 0 ≺₀ y :=
  .of_littleO (isLittleO_zero _ _)

lemma bound_zero_iff : x ≲ 0 ↔ Ev (x = 0) :=
  bound_iff_isBigO.trans isBigO_zero_right_iff

lemma little_zero_iff : x ≺₀ 0 ↔ Ev (x = 0) :=
  little_iff_isLittleO.trans isLittleO_zero_right_iff

lemma bound_one_iff : x ≲ 1 ↔ ∃ C : ℝ, Ev (|x| ≤ C) := by
  constructor
  · rintro ⟨C, -, h⟩
    exact ⟨C, by simpa only [abs_one, mul_one] using h⟩
  · rintro ⟨C, h⟩
    exact .of_at C (by simpa only [abs_one, mul_one] using h)

/-! ### Order -/

lemma bound_total (x y : Hy ℝ) : x ≲ y ∨ y ≲ x := by
  have h : Ev (|x| ≤ |y|) ∨ Ev (|y| ≤ |x|) :=
    Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => le_total _ _)
  exact h.imp Bound.of_abs_le Bound.of_abs_le

lemma StrictBound.bound (h : x ≺ y) : x ≲ y := (bound_total x y).resolve_right h

lemma StrictBound.not_bound (h : x ≺ y) : ¬ y ≲ x := h
lemma Bound.not_strict (h : x ≲ y) : ¬ y ≺ x := fun g => g h

lemma Little.bound (h : x ≺₀ y) : x ≲ y := .of_big h.littleO.isBigO

lemma StrictBound.lt_mul (h : x ≺ y) {C : ℝ} (hC : 0 < C) :
    Ev (|x| < C * |y|) := by
  by_contra hn
  apply h
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  have g : Ev (¬ |x| < C * |y|) := Ultrafilter.eventually_not.mpr hn
  filter_upwards [g] with i gi
  exact (le_inv_mul_iff₀ hC).mpr (not_lt.mp gi)

lemma StrictBound.little (h : x ≺ y) : x ≺₀ y := by
  intro C hC
  filter_upwards [h.lt_mul hC] with i hi
  exact hi.le

lemma StrictBound.lt (h : x ≺ y) : Ev (|x| < |y|) := by
  simpa only [one_mul] using h.lt_mul one_pos

lemma StrictBound.nz (h : x ≺ y) : Ev (y ≠ 0) := by
  filter_upwards [h.lt] with i hi
  exact abs_pos.mp ((abs_nonneg _).trans_lt hi)

lemma Little.strict (h : x ≺₀ y) (hy : Ev (y ≠ 0)) : x ≺ y := by
  intro g
  exact g.big.not_isLittleO (Eventually.frequently hy) h.littleO

lemma bound_trichotomy (x y : Hy ℝ) : x ≺ y ∨ x ≐ y ∨ y ≺ x := by
  by_cases hx : x ≲ y
  · by_cases hy : y ≲ x
    · exact .inr (.inl ⟨hx, hy⟩)
    · exact .inl hy
  · exact .inr (.inr hx)

@[refl] lemma SameOrder.refl (x : Hy ℝ) : x ≐ x := ⟨.rfl, .rfl⟩

lemma SameOrder.rfl : x ≐ x := .refl _

@[symm] lemma SameOrder.symm (h : x ≐ y) : y ≐ x := ⟨h.2, h.1⟩

lemma SameOrder.bound (h : x ≐ y) : x ≲ y := h.1

lemma SameOrder.of_ev_eq (h : Ev (x = y)) : x ≐ y :=
  ⟨.of_ev_eq h, .of_ev_eq (EventuallyEq.symm h)⟩

lemma Bound.trans (h : x ≲ y) (g : y ≲ z) : x ≲ z :=
  .of_big (h.big.trans g.big)

lemma Bound.trans_strict (h : x ≲ y) (g : y ≺ z) : x ≺ z :=
  fun bad => g (bad.trans h)

lemma StrictBound.trans_bound (h : x ≺ y) (g : y ≲ z) : x ≺ z :=
  fun bad => h (g.trans bad)

lemma StrictBound.trans (h : x ≺ y) (g : y ≺ z) : x ≺ z :=
  h.trans_bound g.bound

lemma SameOrder.trans (h : x ≐ y) (g : y ≐ z) : x ≐ z :=
  ⟨h.1.trans g.1, g.2.trans h.2⟩

lemma Bound.trans_little (h : x ≲ y) (g : y ≺₀ z) : x ≺₀ z :=
  .of_littleO (h.big.trans_isLittleO g.littleO)

lemma Little.trans_bound (h : x ≺₀ y) (g : y ≲ z) : x ≺₀ z :=
  .of_littleO (h.littleO.trans_isBigO g.big)

lemma Little.trans (h : x ≺₀ y) (g : y ≺₀ z) : x ≺₀ z :=
  h.trans_bound g.bound

instance : Trans Bound Bound Bound := ⟨Bound.trans⟩
instance : Trans Bound StrictBound StrictBound := ⟨Bound.trans_strict⟩
instance : Trans StrictBound Bound StrictBound := ⟨StrictBound.trans_bound⟩
instance : Trans StrictBound StrictBound StrictBound := ⟨StrictBound.trans⟩
instance : Trans SameOrder SameOrder SameOrder := ⟨SameOrder.trans⟩
instance : Trans Bound Little Little := ⟨Bound.trans_little⟩
instance : Trans Little Bound Little := ⟨Little.trans_bound⟩
instance : Trans Little Little Little := ⟨Little.trans⟩
instance : Trans Bound SameOrder Bound := ⟨fun h g => Bound.trans h g.bound⟩
instance : Trans StrictBound SameOrder StrictBound := ⟨fun h g => StrictBound.trans_bound h g.bound⟩
instance : Trans StrictBound Little StrictBound := ⟨fun h g => StrictBound.trans_bound h g.bound⟩
instance : Trans SameOrder Bound Bound := ⟨fun h g => Bound.trans h.bound g⟩
instance : Trans SameOrder StrictBound StrictBound := ⟨fun h g => Bound.trans_strict h.bound g⟩
instance : Trans SameOrder Little Little := ⟨fun h g => Bound.trans_little h.bound g⟩
instance : Trans Little StrictBound StrictBound := ⟨fun h g => Bound.trans_strict h.bound g⟩
instance : Trans Little SameOrder Little := ⟨fun h g => Little.trans_bound h g.bound⟩

lemma Bound.nz (h : x ≲ y) (hx : Ev (x ≠ 0)) : Ev (y ≠ 0) := by
  filter_upwards [hx, h.big.eq_zero_imp] with i hx hg
  exact mt hg hx

lemma Bound.congr (h : x ≲ y) (hx : Ev (x = z)) (hy : Ev (y = w)) : z ≲ w :=
  .of_big (h.big.congr' hx hy)

lemma strict_zero_iff : 0 ≺ x ↔ Ev (x ≠ 0) :=
  ⟨StrictBound.nz, Little.zero.strict⟩

lemma little_one_iff : x ≺₀ 1 ↔ x ≺ 1 :=
  ⟨fun h => h.strict (Eventually.of_forall fun _ => one_ne_zero), StrictBound.little⟩

/-! ### Arithmetic -/

lemma Bound.add (h : x ≲ z) (g : y ≲ z) : x + y ≲ z :=
  .of_big (h.big.add g.big)

lemma Bound.sub (h : x ≲ z) (g : y ≲ z) : x - y ≲ z :=
  .of_big (h.big.sub g.big)

lemma Little.add (h : x ≺₀ z) (g : y ≺₀ z) : x + y ≺₀ z :=
  .of_littleO (h.littleO.add g.littleO)

lemma Little.sub (h : x ≺₀ z) (g : y ≺₀ z) : x - y ≺₀ z :=
  .of_littleO (h.littleO.sub g.littleO)

lemma StrictBound.add (h : x ≺ z) (g : y ≺ z) : x + y ≺ z :=
  (h.little.add g.little).strict h.nz

lemma StrictBound.sub (h : x ≺ z) (g : y ≺ z) : x - y ≺ z :=
  (h.little.sub g.little).strict h.nz

lemma neg_same (x : Hy ℝ) : -x ≐ x :=
  ⟨.of_big (Bound.refl x).big.neg_left, .of_big (Bound.refl x).big.neg_right⟩

lemma abs_same (x : Hy ℝ) : |x| ≐ x :=
  ⟨.of_big (Bound.refl x).big.abs_left, .of_big (Bound.refl x).big.abs_right⟩

lemma Bound.neg (h : x ≲ y) : -x ≲ y := (neg_same _).1.trans h
lemma Bound.abs (h : x ≲ y) : |x| ≲ y := (abs_same _).1.trans h

lemma Bound.mul (h : x ≲ z) (g : y ≲ w) : x * y ≲ z * w :=
  .of_big (h.big.mul g.big)

lemma SameOrder.mul (h : x ≐ z) (g : y ≐ w) : x * y ≐ z * w :=
  ⟨h.1.mul g.1, h.2.mul g.2⟩

lemma Little.mul_bound (h : x ≺₀ z) (g : y ≲ w) : x * y ≺₀ z * w :=
  .of_littleO (h.littleO.mul_isBigO g.big)

lemma Bound.mul_little (h : x ≲ z) (g : y ≺₀ w) : x * y ≺₀ z * w :=
  .of_littleO (h.big.mul_isLittleO g.littleO)

lemma Little.mul (h : x ≺₀ z) (g : y ≺₀ w) : x * y ≺₀ z * w :=
  h.mul_bound g.bound

lemma StrictBound.mul_bound (h : x ≺ z) (g : y ≲ w) (hw : Ev (w ≠ 0)) : x * y ≺ z * w := by
  apply (h.little.mul_bound g).strict
  filter_upwards [h.nz, hw] with i using mul_ne_zero

lemma Bound.mul_strict (h : x ≲ z) (g : y ≺ w) (hz : Ev (z ≠ 0)) : x * y ≺ z * w := by
  apply (h.mul_little g.little).strict
  filter_upwards [hz, g.nz] with i using mul_ne_zero

lemma StrictBound.mul (h : x ≺ z) (g : y ≺ w) : x * y ≺ z * w :=
  h.mul_bound g.bound g.nz

lemma Bound.pow (h : x ≲ y) (n : ℕ) : x ^ n ≲ y ^ n := .of_big (h.big.pow n)

lemma Bound.const_mul (c : ℝ) (h : x ≲ y) : c * x ≲ y := .of_big (h.big.const_mul_left c)

lemma Bound.inv_rev (h : x ≲ y) (hx : Ev (x ≠ 0)) : y⁻¹ ≲ x⁻¹ := by
  apply Bound.of_big
  apply h.big.inv_rev
  filter_upwards [hx] with i hi hi' using (hi hi').elim

lemma SameOrder.inv (h : x ≐ y) : x⁻¹ ≐ y⁻¹ :=
  ⟨.of_big (h.2.big.inv_rev h.1.big.eq_zero_imp), .of_big (h.1.big.inv_rev h.2.big.eq_zero_imp)⟩

lemma Bound.sum {ι : Type*} {f : Hy (ι → ℝ)} {s : Finset ι}
    (h : ∀ i ∈ s, f i ≲ y) : ∑ i ∈ s, f i ≲ y :=
  .of_big (IsBigO.fun_sum (A := fun i j => @f j i) fun i hi => (h i hi).big)

lemma Little.sum {ι : Type*} {f : Hy (ι → ℝ)} {s : Finset ι}
    (h : ∀ i ∈ s, f i ≺₀ y) : ∑ i ∈ s, f i ≺₀ y :=
  .of_littleO (IsLittleO.fun_sum fun i hi => (h i hi).littleO)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
