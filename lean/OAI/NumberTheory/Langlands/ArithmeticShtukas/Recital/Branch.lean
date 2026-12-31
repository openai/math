module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Sample
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Branch
public import OAI.NumberTheory.Langlands.PlacesFrobenius
import OAI.NumberTheory.Langlands.PlacesRational

import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Riff coefficients at arithmetic sectors -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital

open _root_.NumberField ArithmeticIntersections.Meters

variable {p q : Nat.Primes} {E : GField}

private lemma sep {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (f : R →+* S) {n : ℕ} (hn : (n : S) ≠ 0) {x y : R}
    (hx : x ^ n = 1) (hy : y ^ n = 1) (h : f x = f y) : x = y := by
  have hn' : n ≠ 0 := by rintro rfl; simp at hn
  have hy' : f y ≠ 0 := by
    have := congrArg f hy
    intro hh
    rw [map_pow, hh, zero_pow hn', map_one] at this
    exact zero_ne_one this
  by_contra dne
  have a := geom_sum₂_mul x y n
  rw [hx, hy, sub_self] at a
  have b := congrArg f ((mul_eq_zero.mp a).resolve_right (sub_ne_zero.mpr dne))
  simp only [map_zero, map_sum, map_mul, map_pow, h, geom_sum₂_self] at b
  exact mul_ne_zero hn (pow_ne_zero _ hy') b

open scoped RingTheory

lemma frob_coeff (v : AbovePrime E p) (hne : p ≠ q)
    {x : 𝓞 E} {n : ℕ} (hx : x ^ (q.val ^ n) = 1) :
    (v.val.arFrob ℚ) • x = x ^ p.val := by
  refine sep (Ideal.Quotient.mk v.val.asIdeal) (n := q.val ^ n) ?_ ?_ ?_ ?_
  · rw [Ne, ringChar.spec]
    change ¬ v.val.p.val ∣ _
    rw [v.property]
    exact fun h => hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp
      (p.prop.dvd_of_dvd_pow h)))
  · rw [← smul_pow', hx, smul_one]
  · rw [pow_right_comm, hx, one_pow]
  · apply sub_eq_zero.mp
    rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    simpa [v.property] using FinPlace.arFrob_mod v.val.restrict_rat x

lemma branch_coeff (T : PlaceTower) (p : Nat.Primes) (n : ℕ) :
    ∃ i, ∀ v : AbovePrime (T.K i) p,
    ∃ x : 𝓞 (T.K i),
      IsPrimitiveRoot (x : T.K i) (p.val ^ (n+1)) ∧
      branchEmb T le_rfl v x = root p n := by
  obtain ⟨z,h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgClosure ℚ) (p.val ^ (n+1))
  obtain ⟨i,x,rfl⟩ := T.cover z
  have h' := h.of_map_of_injective (T.K i).emb.injective
  refine ⟨i, fun v => ?_⟩
  obtain ⟨j,_,hj⟩ := (h'.map_of_injective (branchEmb T le_rfl v).injective).eq_pow_of_pow_eq_one
    (root_primitive n).pow_eq_one
  rw [← map_pow] at hj
  have hp := root_primitive (p:=p) n
  rw [← hj] at hp
  have hp' := hp.of_map_of_injective (branchEmb T le_rfl v).injective
  refine ⟨⟨x^j,?_⟩,hp',hj⟩
  exact IsIntegral.of_pow (n := p.val ^ (n+1)) (pow_pos p.prop.pos _)
    (by rw [hp'.pow_eq_one]; exact isIntegral_one)

lemma fixes_coeff {m : ℕ} [NeZero m] {x : 𝓞 E}
    (hx : IsPrimitiveRoot (x : E) m) (g h : Gal(E/ℚ)) (hh : h (x:E) = x) :
    (g*h)⁻¹ • x = g⁻¹ • x := by
  ext
  change (g*h)⁻¹ (x:E) = g⁻¹ (x:E)
  obtain ⟨j,_,hj⟩ := hx.eq_pow_of_pow_eq_one (hx.map_of_injective (g⁻¹).injective).pow_eq_one
  rw [mul_inv_rev, AlgEquiv.mul_apply, ← hj]
  apply h.injective
  exact (h.apply_symm_apply _).trans ((map_pow h (x:E) _).trans (congrArg (· ^ j) hh)).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
