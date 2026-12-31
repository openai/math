module

public import OAI.AlgebraicGeometry.Langlands.TateAlg.Distinguished
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

import OAI.AlgebraicGeometry.Langlands.AffinoidNoetherNormalization
import OAI.AlgebraicGeometry.Langlands.TateAlg.Weierstrass
import OAI.AlgebraicGeometry.Langlands.TateAlg.Shear
import OAI.AlgebraicGeometry.Langlands.TateAlg.TateSplit
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Weierstrass preparation and factoriality of the Tate algebra
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.TateAlg.Distinguished

variable {A : Type*} [NormedCommRing A] [IsUltrametricDist A]
  [NormOneClass A] [Nontrivial A]
  {n : ℕ} {x : TateAlg Unit A}

omit [Nontrivial A] in
lemma prepare [CompleteSpace A] (hx : Distinguished n x) :
    ∃ p : Polynomial A, p.Monic ∧ p.degree = n ∧ Distinguished n (ofPolynomial p) ∧
      ∃ u, IsUnit u ∧ ‖u - 1‖ < 1 ∧ ofPolynomial p = u * x := by
  obtain ⟨p,hp,hd,hc⟩ := hx.exists_monic_close
  obtain ⟨q,r,he,hr⟩ := hx.exists_division (ofPolynomial p)
  have ht : max ‖q - 1‖ ‖ofPolynomial r‖ < 1 := by
    rw [← hx.norm_mul_add_poly _ _ hr, sub_mul, one_mul, sub_add_eq_add_sub,
      ← he, norm_sub_rev]
    exact hc
  have hq := (max_lt_iff.mp ht).1
  replace hr := hr.trans_eq hd.symm
  have he' : ofPolynomial (p - r) = q * x := by rw [map_sub, he, add_sub_cancel_right]
  refine ⟨_, hp.sub_of_left hr, (Polynomial.degree_sub_eq_left_of_degree_lt hr).trans hd,
    hx.close ?_, q, (Units.ofNearby 1 q (by simpa using hq)).isUnit, hq, he'⟩
  rw [he', ← sub_one_mul]
  exact (norm_mul_le ..).trans_lt (by rw [hx.norm_eq, mul_one]; exact hq)

open scoped Polynomial

lemma dvd_iff {p : Polynomial A} (hp : Distinguished n (ofPolynomial p))
    (hm : p.Monic) (hd : p.degree = n) (b : Polynomial A) :
    ofPolynomial p ∣ ofPolynomial b ↔ p ∣ b := by
  refine ⟨?_, map_dvd ofPolynomial⟩
  rintro ⟨c,hc⟩
  have hr := (Polynomial.degree_modByMonic_lt b hm).trans_eq hd
  let d := ofPolynomial (b /ₘ p) - c
  have hz : d * ofPolynomial p + ofPolynomial (b %ₘ p) = 0 := by
    unfold d
    rw [sub_mul, sub_add_eq_add_sub, ← map_mul, mul_comm (b /ₘ p),
      ← map_add, add_comm _ (b %ₘ p), Polynomial.modByMonic_add_div,
      hc, mul_comm, sub_self]
  have h := hp.norm_mul_add_poly d _ hr
  rw [hz, norm_zero] at h
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hm, ← ofPolynomial_injective.eq_iff, map_zero]
  exact norm_le_zero_iff.mp ((le_max_right ..).trans h.ge)

end OAI.AlgebraicGeometry.Langlands.TateAlg.Distinguished

namespace OAI.AlgebraicGeometry.Langlands.TateAlg

private lemma prime_of_distinguished {A : Type*} [NormedCommRing A] [IsUltrametricDist A]
    [NormOneClass A] [CompleteSpace A] [IsDomain A] [UniqueFactorizationMonoid A]
    {n : ℕ} {x : TateAlg Unit A} (hx : Distinguished n x) (hi : Irreducible x) : Prime x := by
  obtain ⟨p,hm,hd,hp,u,hu,_,eq⟩ := hx.prepare
  have ha : Associated x (ofPolynomial p) :=
    ⟨hu.unit, by rw [IsUnit.unit_spec, mul_comm, eq]⟩
  replace hi := ha.irreducible_iff.mp hi
  have hu' {a b : Polynomial A} (he : p = a * b) (h : IsUnit (ofPolynomial a)) :
      IsUnit a := by
    obtain ⟨d,hd'⟩ := (hp.dvd_iff hm hd b).mp (by
      rw [← h.dvd_mul_left, ← map_mul, ← he])
    refine isUnit_iff_exists_inv.mpr ⟨d, mul_left_cancel₀ hm.ne_zero ?_⟩
    rw [mul_left_comm, ← hd', mul_one, ← he]
  have hp' : Irreducible p := by
    refine ⟨fun h => hi.not_isUnit (h.map ofPolynomial), fun {a b} he => ?_⟩
    exact (hi.isUnit_or_isUnit (by rw [he, map_mul])).imp
      (hu' he) (hu' (he.trans (mul_comm ..)))
  have pp : Prime p := hp'.prime
  rw [ha.prime_iff]
  refine ⟨hi.ne_zero, hi.not_isUnit, fun a b => ?_⟩
  obtain ⟨q,r,rfl,-⟩ := hp.exists_division a
  obtain ⟨q',r',rfl,-⟩ := hp.exists_division b
  rw [add_mul, dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_left ..) _),
    mul_add, dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_left ..) _),
    dvd_add_right (dvd_mul_left ..), dvd_add_right (dvd_mul_left ..),
    ← map_mul, hp.dvd_iff hm hd, hp.dvd_iff hm hd, hp.dvd_iff hm hd]
  exact pp.dvd_or_dvd

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

private lemma factorial_fin (n : ℕ) : UniqueFactorizationMonoid (TateAlg (Fin n) K) := by
  induction n with
  | zero =>
    let e := RingEquiv.ofBijective (algebraMap K (TateAlg (Fin 0) K))
      ⟨(algebraMap K _).injective, surjective_algebraMap⟩
    exact e.toMulEquiv.uniqueFactorizationMonoid_iff.mp inferInstance
  | succ n ih =>
    refine ⟨fun {x} => ⟨fun hx => ?_, Prime.irreducible⟩⟩
    obtain ⟨e,c,m,-,hc,hd⟩ := exists_distinguished hx.ne_zero
    have hu := (isUnit_iff_ne_zero.mpr hc).map (algebraMap K (TateAlg (Fin (n+1)) K))
    have ha : Associated x (c • x) :=
      ⟨hu.unit, by rw [IsUnit.unit_spec, Algebra.smul_def, mul_comm]⟩
    rw [ha.prime_iff, ← MulEquiv.prime_iff e]
    apply prime_of_distinguished hd
    rwa [MulEquiv.irreducible_iff, ← ha.irreducible_iff]

instance {σ : Type*} [Finite σ] : UniqueFactorizationMonoid (TateAlg σ K) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  exact (renameEquiv K e).toMulEquiv.uniqueFactorizationMonoid_iff.mpr (factorial_fin n)

end OAI.AlgebraicGeometry.Langlands.TateAlg
