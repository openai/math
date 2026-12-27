module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Valp
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-! # Cyclotomic valuation
Valuation `1/(p^n (p-1))` of a primitive p^(n+1)-st root minus one.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Polynomial
namespace BSD.Common.Hodge

variable (p : Nat.Primes) {K : Type*} [NormedField K] [IsUltrametricDist K]


lemma valp_finset_prod {ι : Type*} (s : Finset ι) (f : ι → K) :
    valp p (∏ i ∈ s, f i) = ∑ i ∈ s, valp p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, AddValuation.map_mul, ih]

lemma valp_pow_sub_pow (x y : K) (hx : 0 ≤ valp p x) (hy : 0 ≤ valp p y) (n : ℕ) :
    valp p (x - y) ≤ valp p (x^n - y^n) := by
  rw [← geom_sum₂_mul, AddValuation.map_mul]
  apply le_add_of_nonneg_left
  apply AddValuation.map_le_sum
  intro i _
  rw [AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow]
  exact add_nonneg (nsmul_nonneg hx _) (nsmul_nonneg hy _)

lemma valp_root_le {x y : K} {n : ℕ} [NeZero n] (hx : IsPrimitiveRoot x n) (hy : y ^ n = 1) :
    valp p (1 - x) ≤ valp p (1 - y) := by
  have h : 0 ≤ valp p x := by
    rw [valp_nonneg]
    by_contra! h
    have := one_lt_pow₀ h (NeZero.ne n)
    simp [← norm_pow, hx.pow_eq_one] at this
  obtain ⟨k, _, rfl⟩ := hx.eq_pow_of_pow_eq_one hy
  simpa using valp_pow_sub_pow p 1 x (by simp) h k


variable [NormedAlgebra ℚ_[p] K]

lemma valp_cyclo {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ ((p : ℕ)^(n+1))) :
    valp p (1 - ζ) = ↑(1 / ((p : ℕ)^n * ((p : ℕ) - 1 : ℝ))) := by
  have hpow : 1 < (p : ℕ)^(n+1) := one_lt_pow₀ p.2.one_lt (Nat.succ_ne_zero _)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, valp p (1 - ζ) = ↑r :=
    ⟨_, valp_of_ne_zero p (sub_ne_zero.mpr (Ne.symm <| hζ.ne_one hpow))⟩
  have hv : valp p (eval 1 (cyclotomic ((p : ℕ)^(n+1)) K)) = 1 := by
    rw [eval_one_cyclotomic_prime_pow, valp_p]
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, valp_finset_prod,
    Finset.sum_congr rfl (g := fun _ => (r : WithTop ℝ)) (fun x hx => by
      replace hx := (mem_primitiveRoots (zero_lt_one.trans hpow)).mp hx
      rw [eval_sub, eval_X, eval_C, ← hr]
      exact le_antisymm (valp_root_le p hx hζ.pow_eq_one) (valp_root_le p hζ hx.pow_eq_one)),
    Finset.sum_const, hζ.card_primitiveRoots, Nat.totient_prime_pow_succ p.2,
    ← WithTop.coe_nsmul, ← WithTop.coe_one, WithTop.coe_eq_coe, nsmul_eq_mul] at hv
  have hp : (1:ℝ) < (p:ℕ) := by exact_mod_cast p.2.one_lt
  push_cast [p.2.one_lt.le] at hv
  rw [hr, WithTop.coe_eq_coe, eq_div_iff (by positivity), mul_comm, hv]


lemma valp_cyclo' {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ ((p : ℕ)^(n+1))) :
    valp p (ζ - 1) = ↑(1 / ((p : ℕ)^n * ((p : ℕ) - 1 : ℝ))) := by
  rw [← neg_sub, AddValuation.map_neg, valp_cyclo p hζ]

end BSD.Common.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer
