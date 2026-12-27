module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EulerQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Coeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler

/-!
# Arithmetic of inverse Euler factors

Over ℚ we show the reversed characteristic polynomial and its reverse
are coprime: roots are outside and inside the unit circle respectively.
Also relate it to the integral Euler polynomial.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Nat (Primes)
open Polynomial

namespace Euler

variable {ι : Type*} [Base ι] {E : Euler ι} {σ : ℝ}

lemma Good.isCoprime_reverse (h : E.Good σ) (hσ : σ < 0) (v : ι) :
    IsCoprime (E v).reverse (E v).reverse.reverse := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro x
  simp only [coe_aeval_eq_eval]
  by_contra! hh
  have hx : x ≠ 0 := by
    rintro rfl
    simpa only [← coeff_zero_eq_eval_zero, coeff_zero_reverse,
      (h.monic v).leadingCoeff, one_ne_zero] using hh.1
  have flip {y : ℂ} (hy : y ≠ 0) {P : ℂ[X]} (hp : P.reverse.eval y = 0) :
      P.eval y⁻¹ = 0 := by
    let := invertibleOfNonzero (inv_ne_zero hy)
    have he := eval₂_reverse_eq_zero_iff (RingHom.id ℂ) y⁻¹ P
    simpa only [invOf_eq_inv, inv_inv, eval₂_id, hp, true_iff] using he
  have bound {y : ℂ} (hy : (E v).eval y = 0) : ‖y‖ < 1 :=
    lt_of_le_of_lt (h.root_le v _ ((mem_roots (h.monic v).ne_zero).mpr hy))
      (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast Base.one_lt v) hσ)
  have h₁ := bound (flip hx hh.1)
  have h₂ := bound (flip (inv_ne_zero hx) (flip hx hh.2))
  rw [norm_inv] at h₁
  rw [inv_inv] at h₂
  exact h₁.not_ge ((one_le_inv₀ (norm_pos_iff.mpr hx)).mpr h₂.le)

end Euler


namespace EC

variable (E : EC ℚ) (p q : Primes)

theorem reverse_map {k K : Type*} [Field k] [Field K] (f : k →+* K) (P : k[X]) :
    (P.map f).reverse = P.reverse.map f := by
  rw [reverse, reverse, reflect_map, natDegree_map_eq_of_injective f.injective]

theorem isCoprime_reverse :
    IsCoprime (E.eulerQ q).reverse (E.eulerQ q).reverse.reverse := by
  rw [← isCoprime_map (algebraMap ℚ ℂ), ← reverse_map, ← reverse_map, ← reverse_map,
    E.eulerCompatible.map_eulerQ]
  exact E.eulerCompatible.good.isCoprime_reverse (by norm_num) _

theorem reverse_eulerQ :
    (E.eulerQ q).reverse =
      ((E.eulerPoly q).map (algebraMap ℤ ℚ)).comp (C ((q.val:ℚ)⁻¹) * X) := by
  apply map_injective _ (algebraMap ℚ ℂ).injective
  rw [← reverse_map, E.eulerCompatible.map_eulerQ, map_comp, map_map,
    ← IsScalarTower.algebraMap_eq, E.map_eulerPoly, Polynomial.map_mul,
    map_C, map_inv₀, map_natCast (algebraMap ℚ ℂ), map_X, comp_assoc, mul_comp, C_comp, X_comp,
    ← mul_assoc, ← C_mul, mul_inv_cancel₀ (by exact_mod_cast q.prop.ne_zero),
    C_1, one_mul, comp_X]

theorem pFactor_eq (n : ℤ) :
    E.pFactor q n = aeval ((q.val:ℚ)^(-n - 1)) (E.eulerPoly q) := by
  rw [GS.pFactor, reverse_eulerQ, eval_comp, eval_mul, eval_C, eval_X, eval_map, aeval_def,
    zpow_sub₀ (by exact_mod_cast q.prop.ne_zero : (q.val:ℚ) ≠ 0),
    zpow_one, div_eq_inv_mul]

/-- Euler polynomial over ℤp in the arithmetic normalisation of P6
(covariant Tate, geometric Frobenius, determinant of 1-XF).
For q ≠ p. -/
@[expose] noncomputable def localPoly : Polynomial ℤ_[p] :=
  ((E.eulerPoly q).map (algebraMap ℤ ℤ_[p])).comp (C (Ring.inverse (q.val:ℤ_[p])) * X)

theorem coeff_zero_localPoly : (E.localPoly p q).coeff 0 = 1 := by
  simp [localPoly, eulerPoly, coeff_zero_eq_eval_zero]

variable {p q}

private theorem map_inverse (hq : q ≠ p) {R : Type*} [CommRing R] (f : ℤ_[p] →+* R) :
    f (Ring.inverse (q.val:ℤ_[p])) = Ring.inverse (q.val:R) := by
  have hu : IsUnit (q.val:ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, Nat.coprime_primes p.prop q.prop]
    exact fun e => hq (Subtype.ext e.symm)
  rw [← map_natCast f]
  apply (hu.map f).mul_right_inj.mp
  rw [Ring.mul_inverse_cancel _ (hu.map f), ← map_mul, Ring.mul_inverse_cancel _ hu, map_one]

theorem eval₂_localPoly (hq : q ≠ p) {R : Type*} [CommRing R]
    (f : ℤ_[p] →+* R) (x : R) :
    (E.localPoly p q).eval₂ f x =
      aeval (Ring.inverse (q.val:R) * x) (E.eulerPoly q) := by
  rw [localPoly, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X, eval₂_map, map_inverse hq, aeval_def,
    Subsingleton.elim (f.comp _) (algebraMap ℤ R)]

theorem map_localPoly (hq : q ≠ p) :
    (E.localPoly p q).map (algebraMap ℤ_[p] ℚ_[p]) =
      (E.eulerQ q).reverse.map (algebraMap ℚ ℚ_[p]) := by
  rw [localPoly, reverse_eulerQ, map_comp, map_comp, map_map, map_map,
    ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq,
    Polynomial.map_mul, map_C, map_X, Polynomial.map_mul, map_C, map_X,
    map_inverse hq, Ring.inverse_eq_inv, map_inv₀ (algebraMap ℚ ℚ_[p]),
    map_natCast (algebraMap ℚ ℚ_[p])]

theorem localPoly_coprime (hq : q ≠ p) :
    let P := (E.localPoly p q).map (algebraMap ℤ_[p] ℚ_[p])
    IsCoprime P P.reverse := by
  dsimp only
  rw [map_localPoly _ hq, reverse_map, isCoprime_map]
  exact E.isCoprime_reverse q

end EC
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
