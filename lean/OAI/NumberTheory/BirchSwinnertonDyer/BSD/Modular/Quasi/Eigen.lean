module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes

/-!
Arithmetic data for the Criterion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open Filter Asymptotics

/-- Arithmetic hypotheses on the prospective modular form. -/
structure Eigen (S U : Finset Nat.Primes) (a : ℕ → ℤ) : Prop where
  two : (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈ S
  disjoint : Disjoint S U
  one : a 1 = 1
  delete (q) (h : q ∈ S) (n) : a (q.val * n) = 0
  designated (q) (h : q ∈ U) (n) : a (q.val * n) = a q * a n
  spherical (q) (h : q ∉ S) (h' : q ∉ U) (n) :
    a (q.val * n) = a q * a n - (if q.val ∣ n then q.val * a (n / q.val) else 0)
  growth : (fun n => (a n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ))
  frequent : ∃ᶠ q : Nat.Primes in cofinite, a q ≠ 0

namespace Eigen

variable {S U : Finset Nat.Primes} {a : ℕ → ℤ} (h : Eigen S U a)
include h

theorem zero : a 0 = 0 := by simpa using h.delete _ h.two 0

theorem prime (q) (hq : q ∉ S) (n) :
    a q * a n = a (q.val*n) + if q ∉ U ∧ q.val ∣ n then q.val * a (n/q.val) else 0 := by
  by_cases hu : q ∈ U
  · simp [h.designated q hu, hu]
  · simp [h.spherical q hq hu, hu]


/-- Uniqueness up to scalar, even for coefficients in any abelian group. -/
theorem determine {M : Type*} [AddCommGroup M] (b : ℕ → M)
    (del : ∀ q ∈ S, ∀ n, b (q.val*n) = 0)
    (recurrence : ∀ q ∉ S, ∀ n,
      a q • b n = b (q.val*n) + if q ∉ U ∧ q.val ∣ n then q.val • b (n/q.val) else 0)
    (n) : b n = a n • b 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl|hn
    · rw [h.zero,zero_smul]; simpa using del _ h.two 0
    rcases eq_or_ne n 1 with rfl|ho
    · rw [h.one,one_smul]
    obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd ho
    let q : Nat.Primes := ⟨p,hp⟩
    have l : m < p*m :=
      lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (right_ne_zero_of_mul hn)) hp.one_lt
    change b (q.val*m) = a (q.val*m) • b 1
    by_cases hq : q ∈ S
    · rw [del q hq, h.delete q hq,zero_smul]
    have t := recurrence q hq m
    rw [ih _ l, ih _ ((Nat.div_le_self ..).trans_lt l), ← mul_smul,h.prime q hq m, add_smul] at t
    split at t
    · rw [mul_smul, natCast_zsmul] at t
      exact add_right_cancel t.symm
    · rw [zero_smul] at t
      exact add_right_cancel t.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Eigen
