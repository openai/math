module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Arithmetic

/-!
# Nonstandard proof search

Core API and arithmetic.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

scoped instance [M : World] [Arith M] : OrderBot (★ ℕ) :=
  IsBotZeroClass.toOrderBot _

open RealAPI ComplexAPI

attribute [scoped simp]
  exp_zero exp_le_exp exp_lt_exp log_exp log_zero log_one
  rpow_zero rpow_one one_rpow
  re_zero im_zero re_one im_one re_cI im_cI re_add im_add re_neg im_neg
  re_sub im_sub re_mul im_mul re_real im_real re_star im_star cI_sq star_real
  cnorm_zero cnorm_one cnorm_mul cnorm_neg cnorm_star cnorm_eq_zero cnorm_inv

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
