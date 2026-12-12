module

import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Expand
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Mahler.Dependence
import OAI.Algebra.PowerSeries.Derivation
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation

/-!
# The coefficient algebraicity argument

Differentiate the algebraic dependence between `f(q)` and `f(q⁴)` in two ways:
coefficientwise δ, and radially E (equivalently use ordinary derivative as in proof). If f is nonconstant, this shows
`δf · 4(Ef)₄ = (Ef) · (δf)₄`; taking leading coefficients shows δf is zero.

Cf. also Euler/expand in PadicLogarithms.Gross.AnchorSplitting.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Mahler

open PowerSeries OAI.NumberTheory.Transcendence OAI.Algebra.PowerSeries

variable {F K : Type} [Field F]

abbrev fourth : F⟦X⟧ →ₐ[F] F⟦X⟧ := expand 4 (by decide)

def lead (f : F⟦X⟧) : F := coeff f.order.toNat f

lemma lead_mul (f g : F⟦X⟧) : lead (f*g) = lead f * lead g := by
  simp only [lead, ← constantCoeff_divXPowOrder, divXPowOrder_mul, map_mul]

lemma lead_ne {f : F⟦X⟧} : lead f ≠ 0 ↔ f ≠ 0 :=
  ⟨by rintro h rfl; simp [lead] at h, coeff_order⟩

lemma lead_fourth (f : F⟦X⟧) : lead (fourth f) = lead f := by
  simp [lead]

variable [CharZero F]

lemma lead_four : lead (4 : F⟦X⟧) = 4 := by
  have : order (4 : F⟦X⟧) = 0 := by
    rw [← not_ne_iff, order_ne_zero_iff_constCoeff_eq_zero, map_ofNat]
    norm_num
  simp [lead, this, map_ofNat]

/-- Has nontrivial variation. -/
abbrev Rolling (f : F⟦X⟧) := derivative f ≠ 0

lemma of_quiet {f : F⟦X⟧} (h : ¬ Rolling f) : f = C f.constantCoeff :=
  derivative.ext (by rw [not_not.mp h];simp) (by simp)

lemma lead_deriv (f : F⟦X⟧) :
    lead (derivative (fourth f)) = lead (derivative f) * 4 := by
  rw [fourth, expand_apply, derivative_subst (HasSubst.X_pow (by decide)),
    lead_mul]
  rw [← expand_apply 4 (by decide), ← fourth, lead_fourth]
  have : lead (derivative ((X : F⟦X⟧)^4)) = 4 := by
    rw [derivative_pow]
    simp
    rw [lead_mul,lead_four]; simp [lead]
  rw [this]

lemma Rolling.fourth {f : F⟦X⟧} (h : Rolling f) : Rolling (fourth f) :=
  lead_ne.mp (by rw [lead_deriv]; exact mul_ne_zero (lead_ne.mpr h) (by norm_num))

variable [Field K] [Algebra K F]

abbrev D (K : Type) [Field K] [Algebra K F] : Derivation K F⟦X⟧ F⟦X⟧ :=
  (derivative (R := F)).restrictScalars K

omit [CharZero F] in
private lemma coeffD_fourth (δ : Derivation K F F) (f : F⟦X⟧) :
    coeffDeriv δ (fourth f) = fourth (coeffDeriv δ f) := by
  ext n
  simp [OAI.Algebra.PowerSeries.coeff_coeffDeriv, fourth, coeff_expand, apply_ite δ]

abbrev Dep (K : Type) [Field K] [Algebra K F] (a b : F⟦X⟧) :=
  ¬ AlgebraicIndependent K ![a,b]

variable [CharZero K] {f : F⟦X⟧}

lemma algebraic (h : Rolling f) (dep : Dep K f (fourth f)) (n : ℕ) :
    IsAlgebraic K (coeff n f) := by
  apply FieldDerivation.isAlgebraic_iff_deriv_zero.mpr
  intro δ
  have e := (pair _ _ dep (D K) h.fourth).2 (coeffDeriv δ)
  change _ * derivative _ = derivative _ * _ at e
  have r := congrArg lead e
  rw [lead_mul,lead_mul,coeffD_fourth,lead_fourth,lead_deriv] at r
  have z : lead (coeffDeriv δ f) * lead (derivative f) * 3 = 0 := by
    linear_combination r
  have c : coeffDeriv δ f = 0 := by
    by_contra ne
    exact mul_ne_zero (mul_ne_zero (lead_ne.mpr ne) (lead_ne.mpr h)) (by norm_num) z
  rw [← OAI.Algebra.PowerSeries.coeff_coeffDeriv,c,map_zero]

lemma alg_quiet (h : ¬ Rolling f) {g : F⟦X⟧} (hg : Rolling g) (dep : Dep K f g)
    (n : ℕ) : IsAlgebraic K (coeff n f) := by
  apply FieldDerivation.isAlgebraic_iff_deriv_zero.mpr
  intro δ
  have e := (pair _ _ dep (D K) hg).2 (coeffDeriv δ)
  rw [show D K f = 0 from not_not.mp h, zero_mul] at e
  rw [← OAI.Algebra.PowerSeries.coeff_coeffDeriv,(mul_eq_zero.mp e).resolve_right hg,map_zero]

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Mahler
