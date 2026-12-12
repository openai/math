module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Growth
public import Mathlib.Tactic.FunProp
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.StandardInt

/-!
# Certifying absolute constants by positive expressions

`Budgeted f`, a function property supported by `fun_prop`.
Write your format multiplier or error cutoff as an ordinary
Lean function `f`, for use *inside* the model (no star syntax).
Externally we often need to know: evaluated on standard
naturals or nonnegative reals not too small nor too large, is it
of the same kind? Just certify it `Budgeted`.

For real arithmetic here, we use *positive* expressions
(with zero also permitted); one can use division without any
proof obligations. Avoiding negative terms protects against
unexpected cancellation in nonstandard models.

Credits as throughout, and in particular for the arithmetic methods
of Zilber–Pink whose absoluteness is the point of this tool.
Uses mathlib `fun_prop`.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

/-- A designated cut for budgeting. -/
class SafeBudget (X : Type) where
  Safe : [M : World] → [Arith M] → ★ X → Prop

instance : SafeBudget ℕ := ⟨Standard⟩

structure SafeBill [M : World] [Arith M] (x : ★ ℝ) : Prop where
  nonneg : 0 ≤ x
  limited : Limited x
  inv_limited : Limited x⁻¹

instance : SafeBudget ℝ := ⟨SafeBill⟩

variable {X Y Z : Type} [SafeBudget X] [SafeBudget Y] [SafeBudget Z]
  [Nonempty Y] [Nonempty Z]

open SafeBudget

instance [Nonempty X] : SafeBudget (X × Y) where
  Safe p := Safe ☆(p.1) ∧ Safe ☆(p.2)

@[fun_prop] def Budgeted (f : X → Y) : Prop :=
  ∀ᵂ M, ∀ x : ★ X, Safe x → Safe ☆(f x)

namespace Budgeted

@[fun_prop] theorem id [Nonempty X] : Budgeted fun x : X => x := by
  eventually M =>
  intro x hx
  rw [show ☆x = x by transfer; rfl]
  exact hx

@[fun_prop] theorem comp {f : Y → Z} {g : X → Y} (hf : Budgeted f) (hg : Budgeted g) :
    Budgeted fun x => f (g x) := by
  eventually M =>
  intro x hx
  refine (congrArg Safe ?_).mp (‡hf _ (‡hg _ hx))
  transfer; rfl

@[fun_prop] theorem pair {f : X → Y} {g : X → Z} (hf : Budgeted f) (hg : Budgeted g) :
    Budgeted fun x => (f x, g x) := by
  eventually M =>
  intro x hx
  refine ⟨?_, ?_⟩
  · refine (congrArg Safe ?_).mp (‡hf _ hx)
    transfer; rfl
  · refine (congrArg Safe ?_).mp (‡hg _ hx)
    transfer; rfl

@[fun_prop] theorem fst [Nonempty X] : Budgeted fun p : X × Y => p.1 := by
  eventually M =>
  exact fun _ hp => hp.1

@[fun_prop] theorem snd [Nonempty X] : Budgeted fun p : X × Y => p.2 := by
  eventually M =>
  exact fun _ hp => hp.2

@[fun_prop] theorem const_nat (n : ℕ) : Budgeted fun _ : X => n := by
  eventually M =>
  intro x hx
  refine (congrArg Standard ?_).mp ‡(standard_fixed n)
  transfer; rfl

theorem nat_le {f : X → ℕ} (hf : Budgeted f) {g : X → ℕ} (hle : ∀ x, g x ≤ f x) :
    Budgeted g := by
  eventually M =>
  intro x hx
  exact Standard.of_le (‡hf _ hx) (by transfer; exact hle _)

@[fun_prop] theorem nat_add : Budgeted fun p : ℕ × ℕ => p.1 + p.2 := by
  eventually M =>
  intro p hp
  refine (congrArg Standard ?_).mp (Standard.add hp.1 hp.2)
  transfer; rfl

@[fun_prop] theorem nat_mul : Budgeted fun p : ℕ × ℕ => p.1 * p.2 := by
  eventually M =>
  intro p hp
  refine (congrArg Standard ?_).mp (Standard.mul hp.1 hp.2)
  transfer; rfl

@[fun_prop] theorem nat_max : Budgeted fun p : ℕ × ℕ => max p.1 p.2 := by
  eventually M =>
  intro p hp
  refine (congrArg Standard ?_).mp (Standard.max hp.1 hp.2)
  transfer; rfl

@[fun_prop] theorem nat_pow : Budgeted fun p : ℕ × ℕ => p.1 ^ p.2 := by
  eventually M =>
  intro p hp
  refine (congrArg Standard ?_).mp (‡standard_pow hp.1 hp.2)
  transfer; rfl

@[fun_prop] theorem nat_succ : Budgeted Nat.succ := by
  change Budgeted fun x : ℕ => x + 1
  fun_prop

@[fun_prop] theorem nat_min : Budgeted fun p : ℕ × ℕ => min p.1 p.2 :=
  fst.nat_le fun _ => min_le_left ..

@[fun_prop] theorem nat_sub : Budgeted fun p : ℕ × ℕ => p.1 - p.2 :=
  fst.nat_le fun _ => Nat.sub_le ..

@[fun_prop] theorem nat_div : Budgeted fun p : ℕ × ℕ => p.1 / p.2 :=
  fst.nat_le fun _ => Nat.div_le_self ..

@[fun_prop] theorem nat_mod : Budgeted fun p : ℕ × ℕ => p.1 % p.2 :=
  fst.nat_le fun _ => Nat.mod_le ..

variable [Nonempty X]

theorem binary {f : X × Y → Z} (hf : Budgeted f) :
    ∀ᵂ M, ∀ (x : ★ X) (y : ★ Y), Safe x → Safe y → Safe ☆(f (x,y)) := by
  eventually M =>
  intro x y hx hy
  refine (congrArg Safe ?_).mp (‡hf ☆(x,y) ⟨?_, ?_⟩)
  · transfer; rfl
  · refine (congrArg Safe ?_).mp hx
    transfer; rfl
  · refine (congrArg Safe ?_).mp hy
    transfer; rfl

/-- Primitive recursion with parameters. -/
theorem recursion {f : X → ℕ → Y} (h₀ : Budgeted fun x => f x 0)
    (g : X × ℕ × Y → Y) (hg : Budgeted g)
    (he : ∀ x n, f x (n+1) = g (x,n,f x n)) :
    Budgeted fun p : X × ℕ => f p.1 p.2 := by
  eventually M =>
  have main (x : ★ X) (hx : Safe x) (n : ★ ℕ) (hn : Standard n) : Safe ☆(f x n) := by
    refine Standard.induction (P := fun n : ★ ℕ => Safe ☆(f x n)) ?_ ?_ hn
    · refine (congrArg Safe ?_).mp (‡h₀ x hx)
      transfer; rfl
    · intro n hn ih
      refine (congrArg Safe ?_).mp (‡(binary hg) x ☆(n, f x n) hx ⟨?_,?_⟩)
      · transfer; exact (he ..).symm
      · refine (congrArg Standard ?_).mp hn
        transfer; rfl
      · refine (congrArg Safe ?_).mp ih
        transfer; rfl
  intro p hp
  refine (congrArg Safe ?_).mp (main _ hp.1 _ hp.2)
  transfer; rfl

end Budgeted

theorem limited_fixed (x : ℝ) : ∀ᵂ M, Limited ☆x := by
  obtain ⟨n,h⟩ := exists_nat_ge |x|
  eventually M =>
  exact (Standard.limited ‡(standard_fixed n)).of_abs_le (by
    transfer
    exact h)

namespace SafeBill

theorem fixed (x : ℝ) (hx : 0 ≤ x) : ∀ᵂ M, SafeBill ☆x := by
  eventually M =>
  refine ⟨?_, ‡(limited_fixed x), ?_⟩
  · transfer; exact hx
  · refine (congrArg Limited ?_).mp ‡(limited_fixed x⁻¹)
    transfer; rfl

variable [M : World] [Arith M] {x y : ★ ℝ}

theorem of_one_le (hx : 1 ≤ x) (hl : Limited x) : SafeBill x :=
  let h := zero_le_one.trans hx
  ⟨h, hl, Limited.one.of_le (inv_nonneg.mpr h) (inv_le_one_of_one_le₀ hx)⟩

theorem of_limited (hx : 0 ≤ x) (hl : Limited x) (hn : ¬ Tiny x) : SafeBill x :=
  ⟨hx, hl, limited_inv hn⟩

theorem zero : SafeBill 0 := ⟨le_rfl, Limited.zero, by simp⟩

theorem not_tiny (hx : SafeBill x) (h : x ≠ 0) : ¬ Tiny x :=
  fun he => not_tiny_one (by simpa [h] using he.mul_limited hx.inv_limited)

theorem add (hx : SafeBill x) (hy : SafeBill y) : SafeBill (x+y) := by
  rcases eq_or_ne x 0 with rfl | h
  · simpa
  exact of_limited (add_nonneg hx.nonneg hy.nonneg) (hx.limited.add hy.limited)
    (fun he => hx.not_tiny h (he.of_le hx.nonneg (le_add_of_nonneg_right hy.nonneg)))

protected theorem max (hx : SafeBill x) (hy : SafeBill y) : SafeBill (max x y) := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

protected theorem min (hx : SafeBill x) (hy : SafeBill y) : SafeBill (min x y) := by
  rcases le_total x y with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

protected theorem mul (hx : SafeBill x) (hy : SafeBill y) : SafeBill (x * y) :=
  ⟨mul_nonneg hx.nonneg hy.nonneg, hx.limited.mul hy.limited, by
    rw [mul_inv]; exact hx.inv_limited.mul hy.inv_limited⟩

protected theorem inv (hx : SafeBill x) : SafeBill x⁻¹ :=
  ⟨inv_nonneg.mpr hx.nonneg, hx.inv_limited, by rw [inv_inv]; exact hx.limited⟩

protected theorem div (hx : SafeBill x) (hy : SafeBill y) : SafeBill (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

open RealAPI

protected theorem exp (hx : Limited x) : SafeBill (sExp x) :=
  ⟨(exp_pos _).le, hx.exp, by rw [← exp_neg]; exact hx.neg.exp⟩

protected theorem rpow (hx : SafeBill x) (hy : SafeBill y) : SafeBill (x ^ y) := by
  refine ⟨rpow_nonneg hx.nonneg _, hx.limited.rpow hy.limited hx.nonneg hy.nonneg, ?_⟩
  have h := hx.inv_limited.rpow hy.limited hx.inv.nonneg hy.nonneg
  rwa [← one_div x, div_rpow (M := M) zero_le_one hx.nonneg, one_rpow, one_div] at h

theorem of_standard {n : ★ ℕ} (hn : Standard n) : SafeBill n := by
  obtain ⟨k,rfl⟩ := hn
  rw [coeNR,map_natCast]
  rcases k with _ | k
  · simpa using zero (M := M)
  exact of_one_le (Nat.one_le_cast.mpr k.succ_pos) (Limited.natCast _)

theorem st_pos (hx : SafeBill x) (h : x ≠ 0) : 0 < st x :=
  lt_of_le_of_ne' (st_nonneg hx.nonneg) (fun he => hx.not_tiny h (hx.limited.st_zero_iff.mp he))

theorem of_st_pos (h : 0 < st x) : SafeBill x :=
  of_limited (pos_of_st_pos h).le (limited_of_st_ne_zero h.ne') (not_tiny_of_st_ne_zero h.ne')

end SafeBill

namespace Budgeted

@[fun_prop] theorem const_real (x : ℝ) (hx : 0 ≤ x) : Budgeted fun _ : X => x := by
  eventually M =>
  intro _ _
  refine (congrArg SafeBill ?_).mp ‡(SafeBill.fixed x hx)
  transfer; rfl

@[fun_prop] theorem real_add : Budgeted fun p : ℝ × ℝ => p.1 + p.2 := by
  eventually M =>
  intro p hp
  refine (congrArg SafeBill ?_).mp (SafeBill.add hp.1 hp.2)
  transfer; rfl

@[fun_prop] theorem real_mul : Budgeted fun p : ℝ × ℝ => p.1 * p.2 := by
  eventually M =>
  intro p hp
  refine (congrArg SafeBill ?_).mp (SafeBill.mul hp.1 hp.2)
  transfer; rfl

@[fun_prop] theorem real_div : Budgeted fun p : ℝ × ℝ => p.1 / p.2 := by
  eventually M =>
  intro p hp
  refine (congrArg SafeBill ?_).mp (SafeBill.div hp.1 hp.2)
  transfer; rfl

@[fun_prop] theorem real_max : Budgeted fun p : ℝ × ℝ => max p.1 p.2 := by
  eventually M =>
  intro p hp
  refine (congrArg SafeBill ?_).mp (SafeBill.max hp.1 hp.2)
  transfer; rfl

@[fun_prop] theorem real_min : Budgeted fun p : ℝ × ℝ => min p.1 p.2 := by
  eventually M =>
  intro p hp
  refine (congrArg SafeBill ?_).mp (SafeBill.min hp.1 hp.2)
  transfer; rfl

@[fun_prop] theorem real_rpow : Budgeted fun p : ℝ × ℝ => p.1 ^ p.2 := by
  eventually M =>
  intro p hp
  refine (congrArg SafeBill ?_).mp (SafeBill.rpow hp.1 hp.2)
  transfer; rfl

@[fun_prop] theorem real_inv : Budgeted fun x : ℝ => x⁻¹ := by
  eventually M =>
  intro x hx
  refine (congrArg SafeBill ?_).mp (SafeBill.inv hx)
  transfer; rfl

@[fun_prop] theorem real_exp : Budgeted Real.exp := by
  eventually M =>
  intro x hx
  refine (congrArg SafeBill ?_).mp (SafeBill.exp (SafeBill.limited hx))
  transfer; rfl

@[fun_prop] theorem nat_cast_real : Budgeted fun x : ℕ => (x : ℝ) := by
  eventually M =>
  intro x hx
  refine (congrArg SafeBill ?_).mp (SafeBill.of_standard hx)
  transfer; rfl

@[fun_prop] theorem nat_ceil_real : Budgeted fun x : ℝ => ⌈x⌉₊ := by
  eventually M =>
  intro x hx
  obtain ⟨n,hn⟩ := (SafeBill.limited hx).exists_nat_gt
  apply (standard_natCast n).of_le
  transfer [hn]
  exact Nat.ceil_le.mpr hn.le

@[fun_prop] theorem real_sqrt : Budgeted Real.sqrt := by
  rw [show Real.sqrt = _ from funext Real.sqrt_eq_rpow]
  fun_prop (disch := positivity)

@[fun_prop] theorem real_pow : Budgeted fun p : ℝ × ℕ => p.1 ^ p.2 := by
  simp only [← Real.rpow_natCast]
  fun_prop

end Budgeted

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
