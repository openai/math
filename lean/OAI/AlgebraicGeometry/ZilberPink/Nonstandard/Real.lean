/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.Analysis.SpecialFunctions.Pow.Real
Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Abhimanyu Pallavi Sudhir, Jean Lo, Calle Sönne, Sébastien Gouëzel,
  Rémy Degenne, David Loeffler
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Scalars
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Positive real power estimates and related functions
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open Filter

@[implicit_reducible] def sExp [World] (x : ★ ℝ) : ★ ℝ := ☆(Real.exp x)
@[implicit_reducible] def sLog [World] (x : ★ ℝ) : ★ ℝ := ☆(Real.log x)
@[implicit_reducible] def sSqrt [World] (x : ★ ℝ) : ★ ℝ := ☆(Real.sqrt x)

class RealAPI (M : World) : Prop where
  exp_zero : sExp 0 = 1
  exp_add : ∀ x y, sExp (x+y) = sExp x * sExp y
  exp_neg : ∀ x, sExp (-x) = (sExp x)⁻¹
  exp_sub : ∀ x y, sExp (x-y) = sExp x / sExp y
  exp_pos : ∀ x, 0 < sExp x
  exp_le_exp : ∀ {x y}, sExp x ≤ sExp y ↔ x ≤ y
  exp_lt_exp : ∀ {x y}, sExp x < sExp y ↔ x < y
  add_one_le_exp : ∀ x, x + 1 ≤ sExp x
  exp_log : ∀ {x}, 0 < x → sExp (sLog x) = x
  log_exp : ∀ x, sLog (sExp x) = x
  log_zero : sLog 0 = 0
  log_one : sLog 1 = 0
  log_neg_eq_log : ∀ x, sLog (-x) = sLog x
  log_mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → sLog (x*y) = sLog x + sLog y
  log_div : ∀ {x y}, x ≠ 0 → y ≠ 0 → sLog (x/y) = sLog x - sLog y
  log_inv : ∀ x, sLog x⁻¹ = -sLog x
  log_le_log : ∀ {x y}, 0 < x → x ≤ y → sLog x ≤ sLog y
  log_lt_log : ∀ {x y}, 0 < x → x < y → sLog x < sLog y
  log_pos : ∀ {x}, 1 < x → 0 < sLog x
  rpow_zero : ∀ x : ★ ℝ, x ^ (0 : ★ ℝ) = 1
  rpow_one : ∀ x : ★ ℝ, x ^ (1 : ★ ℝ) = x
  zero_rpow : ∀ {x : ★ ℝ}, x ≠ 0 → (0 : ★ ℝ) ^ x = 0
  one_rpow : ∀ x : ★ ℝ, (1 : ★ ℝ) ^ x = 1
  rpow_def_of_pos : ∀ {x}, 0 < x → ∀ y, x^y = sExp (sLog x * y)
  rpow_add : ∀ {x : ★ ℝ}, 0 < x → ∀ y z : ★ ℝ, x^(y+z) = x^y * x^z
  rpow_neg : ∀ {x : ★ ℝ}, 0 ≤ x → ∀ y : ★ ℝ, x^(-y) = (x^y)⁻¹
  rpow_sub : ∀ {x : ★ ℝ}, 0 < x → ∀ y z : ★ ℝ, x^(y-z) = x^y / x^z
  rpow_mul : ∀ {x : ★ ℝ}, 0 ≤ x → ∀ y z : ★ ℝ, x^(y*z) = (x^y)^z
  mul_rpow : ∀ {x y z : ★ ℝ}, 0 ≤ x → 0 ≤ y → (x*y)^z = x^z * y^z
  div_rpow : ∀ {x y : ★ ℝ}, 0 ≤ x → 0 ≤ y → ∀ z : ★ ℝ, (x/y)^z = x^z / y^z
  rpow_nonneg : ∀ {x : ★ ℝ}, 0 ≤ x → ∀ y : ★ ℝ, 0 ≤ x^y
  rpow_pos_of_pos : ∀ {x : ★ ℝ}, 0 < x → ∀ y : ★ ℝ, 0 < x^y
  rpow_le_rpow : ∀ {x y z : ★ ℝ}, 0 ≤ x → x ≤ y → 0 ≤ z → x^z ≤ y^z
  rpow_lt_rpow : ∀ {x y z : ★ ℝ}, 0 ≤ x → x < y → 0 < z → x^z < y^z
  rpow_le_rpow_of_exponent_le : ∀ {x y z : ★ ℝ}, 1 ≤ x → y ≤ z → x^y ≤ x^z
  rpow_lt_rpow_of_exponent_lt : ∀ {x y z : ★ ℝ}, 1 < x → y < z → x^y < x^z
  log_rpow : ∀ {x}, 0 < x → ∀ y : ★ ℝ, sLog (x^y) = y * sLog x
  rpow_ncast : ∀ (x : ★ ℝ) (n : ★ ℕ), x ^ (n : ★ ℝ) = x ^ n
  rpow_zcast : ∀ (x : ★ ℝ) (n : ★ ℤ), x ^ (n : ★ ℝ) = x ^ n
  sqrt_eq_rpow : ∀ x, sSqrt x = x ^ (1/2 : ★ ℝ)
  sqrt_nonneg : ∀ x, 0 ≤ sSqrt x
  sq_sqrt : ∀ {x}, 0 ≤ x → sSqrt x ^ 2 = x
  sqrt_sq : ∀ {x}, 0 ≤ x → sSqrt (x ^ 2) = x
  sqrt_eq_zero_of_nonpos : ∀ {x}, x ≤ 0 → sSqrt x = 0

theorem RealAPI.event :
    ∀ᶠ M in World.good, RealAPI M := by
  eventually M =>
  exact {
    exp_zero := by transfer; exact Real.exp_zero
    exp_add := by transfer; exact Real.exp_add
    exp_neg := by transfer; exact Real.exp_neg
    exp_sub := by transfer; exact Real.exp_sub
    exp_pos := by transfer; exact Real.exp_pos
    exp_le_exp := by transfer; exact Real.exp_le_exp
    exp_lt_exp := by transfer; exact Real.exp_lt_exp
    add_one_le_exp := by transfer; exact Real.add_one_le_exp
    exp_log := by transfer; exact Real.exp_log
    log_exp := by transfer; exact Real.log_exp
    log_zero := by transfer; exact Real.log_zero
    log_one := by transfer; exact Real.log_one
    log_neg_eq_log := by transfer; exact Real.log_neg_eq_log
    log_mul := by transfer; exact Real.log_mul
    log_div := by transfer; exact Real.log_div
    log_inv := by transfer; exact Real.log_inv
    log_le_log := by transfer; exact Real.log_le_log
    log_lt_log := by transfer; exact Real.log_lt_log
    log_pos := by transfer; exact Real.log_pos
    rpow_zero := by transfer; exact Real.rpow_zero
    rpow_one := by transfer; exact Real.rpow_one
    zero_rpow := by transfer; exact Real.zero_rpow
    one_rpow := by transfer; exact Real.one_rpow
    rpow_def_of_pos := by transfer; exact Real.rpow_def_of_pos
    rpow_add := by transfer; exact Real.rpow_add
    rpow_neg := by transfer; exact Real.rpow_neg
    rpow_sub := by transfer; exact Real.rpow_sub
    rpow_mul := by transfer; exact Real.rpow_mul
    mul_rpow := by transfer; exact Real.mul_rpow
    div_rpow := by transfer; exact Real.div_rpow
    rpow_nonneg := by transfer; exact Real.rpow_nonneg
    rpow_pos_of_pos := by transfer; exact Real.rpow_pos_of_pos
    rpow_le_rpow := by transfer; exact Real.rpow_le_rpow
    rpow_lt_rpow := by transfer; exact Real.rpow_lt_rpow
    rpow_le_rpow_of_exponent_le := by transfer; exact Real.rpow_le_rpow_of_exponent_le
    rpow_lt_rpow_of_exponent_lt := by transfer; exact Real.rpow_lt_rpow_of_exponent_lt
    log_rpow := by transfer; exact Real.log_rpow
    rpow_ncast := by transfer; exact Real.rpow_natCast
    rpow_zcast := by transfer; exact Real.rpow_intCast
    sqrt_eq_rpow := by transfer; simp only [Nat.cast_ofNat]; exact Real.sqrt_eq_rpow
    sqrt_nonneg := by transfer; exact Real.sqrt_nonneg
    sq_sqrt := by transfer; exact Real.sq_sqrt
    sqrt_sq := by transfer; exact Real.sqrt_sq
    sqrt_eq_zero_of_nonpos := by transfer; exact Real.sqrt_eq_zero_of_nonpos
  }

variable [M : World] [RealAPI M]

theorem RealAPI.rpow_natCast (x : ★ ℝ) (n : ℕ) :
    x ^ (n : ★ ℝ) = x ^ n :=
  RealAPI.rpow_ncast x (Core.num M n)

theorem RealAPI.rpow_intCast (x : ★ ℝ) (n : ℤ) :
    x ^ (n : ★ ℝ) = x ^ n :=
  RealAPI.rpow_zcast x (Core.znum M n)

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
