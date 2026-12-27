module
public import Mathlib.Data.Nat.Factorization.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open Nat (Primes)

/-- The Euler omissions corresponding to a positive level. -/
def omitAt (D : ℕ) : Finset Primes :=
  D.primeFactors.subtype _

@[simp] lemma mem_omitAt {D : ℕ} [NeZero D] {p : Primes} :
    p ∈ omitAt D ↔ p.val ∣ D := by
  exact Finset.mem_subtype.trans ((Nat.mem_primeFactors_of_ne_zero (NeZero.ne D)).trans
    (and_iff_right p.prop))

lemma omitAt_mul (D M : ℕ) [NeZero D] [NeZero M] :
    omitAt (D * M) = omitAt D ∪ omitAt M := by
  ext p
  simp [p.prop.dvd_mul]

@[simp] lemma omitAt_one : omitAt 1 = ∅ := by
  ext p
  simp [p.prop.not_dvd_one]

local instance (p : Primes) : NeZero p.val := ⟨p.prop.ne_zero⟩

lemma omitAt_prime (p : Primes) :
    omitAt p.val = {p} := by
  ext q
  rw [mem_omitAt, Finset.mem_singleton,
    Nat.prime_dvd_prime_iff_eq q.prop p.prop]
  exact Nat.Primes.coe_nat_injective.eq_iff

lemma omitAt_pow (D : ℕ) [NeZero D] {k : ℕ} (hk : k ≠ 0) :
    omitAt (D ^ k) = omitAt D := by
  ext p
  rw [mem_omitAt, mem_omitAt]
  exact ⟨p.prop.dvd_of_dvd_pow, fun h => h.trans (dvd_pow_self D hk)⟩

lemma omitAt_mono {D M : ℕ} [NeZero D] [NeZero M] (h : D ∣ M) :
    omitAt D ⊆ omitAt M :=
  fun _ h' => mem_omitAt.2 ((mem_omitAt.1 h').trans h)

lemma omitAt_lcm (D M : ℕ) [NeZero D] [NeZero M] :
    omitAt (D.lcm M) = omitAt D ∪ omitAt M := by
  have : NeZero (D.lcm M) := ⟨Nat.lcm_ne_zero (NeZero.ne D) (NeZero.ne M)⟩
  exact Finset.Subset.antisymm
    ((omitAt_mul D M) ▸ omitAt_mono (Nat.lcm_dvd_mul D M))
    (Finset.union_subset (omitAt_mono (Nat.dvd_lcm_left ..)) (omitAt_mono (Nat.dvd_lcm_right ..)))

lemma exists_mul_pow_lcm (D : ℕ) [NeZero D] (p : Primes) (n : ℕ) :
    ∃ j, D.lcm (p.val ^ n) = D * p.val ^ j := by
  obtain ⟨b, hb⟩ := Nat.dvd_lcm_left D (p.val ^ n)
  have hd := Nat.lcm_dvd_mul D (p.val ^ n)
  rw [hb] at hd
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow p.prop).1
    (Nat.dvd_of_mul_dvd_mul_left (NeZero.pos D) hd)
  exact ⟨j, hb⟩

lemma omitAt_prod (S : Finset Primes) :
    omitAt (∏ p ∈ S, p.val) = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have : NeZero (∏ p ∈ S, p.val) :=
      ⟨Finset.prod_ne_zero_iff.mpr fun p _ => p.prop.ne_zero⟩
    rw [Finset.prod_insert hp, omitAt_mul, omitAt_prime, ih, Finset.singleton_union]

/-- A common level with prescribed omissions for a finite set of conductors. -/
lemma joint_level {α : Type*} (S : Finset Primes) (F : Finset α)
    (N : α → ℕ) (hne : ∀ x ∈ F, N x ≠ 0) (h : ∀ x ∈ F, omitAt (N x) ⊆ S) :
    ∃ D : ℕ, D ≠ 0 ∧ omitAt D = S ∧ ∀ x ∈ F, N x ∣ D := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨_, Finset.prod_ne_zero_iff.mpr ?_, omitAt_prod S, by simp⟩
    exact fun p _ => p.prop.ne_zero
  | @insert x F hx ih =>
    rw [Finset.forall_mem_insert] at hne h
    obtain ⟨D, hD, he, hd⟩ := ih hne.2 h.2
    have : NeZero D := ⟨hD⟩
    have : NeZero (N x) := ⟨hne.1⟩
    refine ⟨N x * D, mul_ne_zero hne.1 hD, ?_, ?_⟩
    · rw [omitAt_mul, he, Finset.union_eq_right.mpr h.1]
    · rw [Finset.forall_mem_insert]
      exact ⟨dvd_mul_right .., fun y hy => (hd y hy).trans (dvd_mul_left ..)⟩

/-- Split a conductor as the prime-free part times a prime power;
subsequently the prime power may be increased arbitrarily. -/
lemma split_level (N : ℕ) [NeZero N] (p : Primes) :
    ∃ B k : ℕ, N = B * p.val ^ k ∧ B.Coprime p.val := by
  have h := Nat.ordProj_mul_ordCompl_eq_self N p.val
  exact ⟨_, _, h.symm.trans (mul_comm ..), (Nat.coprime_ordCompl p.prop (NeZero.ne N)).symm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
