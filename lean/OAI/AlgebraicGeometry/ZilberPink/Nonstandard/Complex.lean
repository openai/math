module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Scalars

/-!
# Complex arithmetic
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open Filter

@[implicit_reducible] def cnorm [World] (x : ★ ℂ) : ★ ℝ := ☆(‖x‖)
@[implicit_reducible] def cre [World] (x : ★ ℂ) : ★ ℝ := ☆x.re
@[implicit_reducible] def cim [World] (x : ★ ℂ) : ★ ℝ := ☆x.im
@[implicit_reducible] def cI [World] : ★ ℂ := ☆Complex.I

scoped instance conjComplex [World] : Star (★ ℂ) :=
  ⟨fun x => ☆(star x)⟩

class ComplexAPI (M : World) : Prop where
  re_add : ∀ x y, cre (x+y) = cre x + cre y
  im_add : ∀ x y, cim (x+y) = cim x + cim y
  re_neg : ∀ x, cre (-x) = -cre x
  im_neg : ∀ x, cim (-x) = -cim x
  re_sub : ∀ x y, cre (x-y) = cre x - cre y
  im_sub : ∀ x y, cim (x-y) = cim x - cim y
  re_zero : cre 0 = 0
  im_zero : cim 0 = 0
  re_one : cre 1 = 1
  im_one : cim 1 = 0
  re_mul : ∀ x y, cre (x*y) = cre x * cre y - cim x * cim y
  im_mul : ∀ x y, cim (x*y) = cre x * cim y + cim x * cre y
  re_cI : cre cI = 0
  im_cI : cim cI = 1
  re_real : ∀ x : ★ ℝ, cre x = x
  im_real : ∀ x : ★ ℝ, cim x = 0
  re_star : ∀ x, cre (star x) = cre x
  im_star : ∀ x, cim (star x) = -cim x
  re_add_im : ∀ x, (cre x : ★ ℂ) + cim x * cI = x
  eq_of_re_im : ∀ {x y}, cre x = cre y → cim x = cim y → x = y
  cI_sq : cI ^ 2 = -1
  star_invol : ∀ x : ★ ℂ, star (star x) = x
  star_mul : ∀ x y : ★ ℂ, star (x*y) = star y * star x
  star_add : ∀ x y : ★ ℂ, star (x+y) = star x + star y
  star_real : ∀ x : ★ ℝ, star (x : ★ ℂ) = x
  cnorm_zero : cnorm 0 = 0
  cnorm_one : cnorm 1 = 1
  cnorm_nonneg : ∀ x, 0 ≤ cnorm x
  cnorm_mul : ∀ x y, cnorm (x*y) = cnorm x * cnorm y
  cnorm_neg : ∀ x, cnorm (-x) = cnorm x
  cnorm_star : ∀ x, cnorm (star x) = cnorm x
  cnorm_add_le : ∀ x y, cnorm (x+y) ≤ cnorm x + cnorm y
  cnorm_eq_zero : ∀ {x}, cnorm x = 0 ↔ x = 0
  cnorm_sq : ∀ x, cnorm x ^ 2 = cre x ^ 2 + cim x ^ 2
  cnorm_real : ∀ x : ★ ℝ, cnorm x = max x (-x)
  cnorm_inv : ∀ x, cnorm (x⁻¹) = (cnorm x)⁻¹
  re_le : ∀ x, cre x ≤ cnorm x
  im_le : ∀ x, cim x ≤ cnorm x

theorem ComplexAPI.event :
    ∀ᶠ M in World.good, ComplexAPI M := by
  eventually M =>
  exact {
    re_add := by transfer; simp
    im_add := by transfer; simp
    re_neg := by transfer; simp
    im_neg := by transfer; simp
    re_sub := by transfer; simp
    im_sub := by transfer; simp
    re_zero := by transfer; simp
    im_zero := by transfer; simp
    re_one := by transfer; simp
    im_one := by transfer; simp
    re_mul := by transfer; simp
    im_mul := by transfer; simp
    re_cI := by transfer; simp
    im_cI := by transfer; simp
    re_real := by transfer; simp
    im_real := by transfer; simp
    re_star := by transfer; simp
    im_star := by transfer; simp
    re_add_im := by transfer; simp
    eq_of_re_im := by transfer; exact Complex.ext
    cI_sq := by transfer; simp
    star_invol := by transfer; simp
    star_mul := by transfer; exact StarMul.star_mul
    star_add := by transfer; simp
    star_real := by transfer; simp
    cnorm_zero := by transfer; simp
    cnorm_one := by transfer; simp
    cnorm_nonneg := by transfer; simp
    cnorm_mul := by transfer; simp
    cnorm_neg := by transfer; simp
    cnorm_star := by transfer; simp
    cnorm_add_le := by transfer; exact norm_add_le
    cnorm_eq_zero := by transfer; exact norm_eq_zero
    cnorm_sq := by transfer; intro x; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    cnorm_real := by transfer; intro x; exact Complex.norm_real _
    cnorm_inv := by transfer; simp
    re_le := by transfer; exact Complex.re_le_norm
    im_le := by transfer; exact Complex.im_le_norm
  }

variable [M : World] [BaseArith M] [ComplexAPI M]

scoped instance conjRingReal : StarRing (★ ℝ) := starRingOfComm
scoped instance : TrivialStar (★ ℝ) := ⟨fun _ => rfl⟩

scoped instance conjRingComplex : StarRing (★ ℂ) where
  toStar := inferInstance
  star_involutive := ComplexAPI.star_invol
  star_mul := ComplexAPI.star_mul
  star_add := ComplexAPI.star_add

scoped instance : StarModule (★ ℝ) (★ ℂ) where
  star_smul x y := by
    rw [star_trivial x, Algebra.smul_def, Algebra.smul_def, star_mul, ← coeRC,
        ComplexAPI.star_real, mul_comm]

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
