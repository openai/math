module

public import OAI.NumberTheory.Beal.Eisenstein.Basic
import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Nat.Prime.Basic
import OAI.NumberTheory.Beal.Eisenstein.TwoCube
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.TwoCubes

open Eisenstein QuadraticAlgebra

/-- Put ρ = √−3. The three factors of the sum of cubes,
after dividing by ρ^e to make them relatively prime, are
α^n, (−1)^e·star (α^n), and minus their sum. -/
structure Solution where
  n : ℕ
  e : ℕ
  α : Eisenstein
  s : ℤ
  prime : n.Prime
  five : 5 ≤ n
  case_e : e = 0 ∨ e = 1
  big : 7 ≤ α.norm
  coprime : IsCoprime α (star α)
  ne : s ≠ 0
  eqn : sqrtm3 ^ e * (α ^ n + (-1) ^ e * star (α ^ n)) =
    -(3 ^ (e * (n-1)) * (s : Eisenstein) ^ n)

namespace Solution

variable (S : Solution)

theorem odd : Odd S.n := S.prime.odd_of_ne_two (by have := S.five; omega)

def X : Eisenstein := S.α ^ S.n
def Z : Eisenstein := (-1) ^ S.e * star S.X
def Y : Eisenstein := S.X + S.Z

theorem equation : sqrtm3 ^ S.e * S.Y =
    -(3 ^ (S.e * (S.n-1)) * (S.s : Eisenstein) ^ S.n) := S.eqn

/-- Trace (sum of the conjugates). -/
def A : ℤ := 2 * S.α.re - S.α.im

/-- Difference of conjugates, divided by √−3. -/
def B : ℤ := S.α.im

theorem polar : (S.A : Eisenstein) + S.B * sqrtm3 = 2 * S.α := by
  ext <;> simp [A, B, sqrtm3]; ring

theorem polar' : (S.A : Eisenstein) - S.B * sqrtm3 = 2 * star S.α := by
  ext <;> simp [A, B, sqrtm3] <;> ring

theorem circle : S.A ^ 2 + 3 * S.B ^ 2 = 4 * S.α.norm := by
  rw [A, B, norm_def]
  ring

theorem off_diag : S.A ≠ S.B := by
  intro h
  have eq : S.α.re = S.α.im := by unfold A B at h; omega
  have u := (coprime_coord S.coprime).isUnit_of_dvd (dvd_of_eq eq)
  have c := S.circle
  rw [h, B, ← eq] at c
  rcases Int.isUnit_iff.mp u with e|e <;>
    rw [e] at c <;> linarith only [S.big, c]

private theorem negated : ∃ T : Solution, T.A = -S.A := by
  refine ⟨{ S with
    α := -S.α
    s := -S.s
    big := by simpa using S.big
    coprime := by simpa using S.coprime.neg_left.neg_right
    ne := neg_ne_zero.mpr S.ne
    eqn := ?_
  }, ?_⟩
  · rw [S.odd.neg_pow, Int.cast_neg, S.odd.neg_pow, star_neg, mul_neg,
      ← neg_add, mul_neg, mul_neg, S.eqn]
  · simp [A]; ring

private theorem conjugate : ∃ T : Solution, T.A = S.A ∧ T.B = -S.B := by
  refine ⟨{ S with
    α := star S.α
    s := (-1)^S.e * S.s
    big := by simpa using S.big
    coprime := by simpa using S.coprime.symm
    ne := mul_ne_zero (pow_ne_zero _ (by decide)) S.ne
    eqn := ?_
  }, ?_, ?_⟩
  · have h := S.eqn
    rw [← star_pow, star_star]
    rcases S.case_e with e|e
    · simp only [e, pow_zero, one_mul] at h ⊢
      rwa [add_comm]
    · simp only [e, pow_one, neg_one_mul] at h ⊢
      rw [Int.cast_neg, S.odd.neg_pow, mul_neg]
      rw [← sub_eq_add_neg, ← neg_sub, mul_neg, sub_eq_add_neg, h]
  · simp [A]; ring
  · simp [B]

include S in
theorem normalized : ∃ T : Solution, 0 ≤ T.A ∧ 0 ≤ T.B := by
  obtain ⟨U,hu⟩ : ∃ U : Solution, 0 ≤ U.A := by
    obtain ⟨T,ht⟩ := S.negated
    by_cases h : 0 ≤ S.A
    · exact ⟨S,h⟩
    · exact ⟨T,by omega⟩
  obtain ⟨T,a,b⟩ := U.conjugate
  by_cases h : 0 ≤ U.B
  · exact ⟨U,hu,h⟩
  · exact ⟨T,by omega⟩

end Solution

variable {x y z s : ℤ} {n e : ℕ} {α : Eisenstein}

private theorem not_isUnit (d : SplitData x y z n e s α)
    (hn : 5 ≤ n) (hx : x ≠ 0) (hy : y ≠ 0) : α.norm ≠ 1 := by
  intro h
  have norm := d.norm_eq
  rw [h, one_pow, mul_one] at norm
  have le : (x+y)^2 ≤ 4 * 3^e := by rw [← norm]; nlinarith [sq_nonneg (x-y)]
  have eq := d.sum_eq
  have sp : 1 ≤ s := d.s_pos
  rcases (show e = 0 ∨ e = 1 by have := d.e_le; omega) with rfl|rfl
  · simp only [zero_mul, pow_zero, one_mul] at norm le eq
    have small : x+y < 3 := by nlinarith only [le]
    have one : s = 1 := by
      by_contra ne
      have large : (2:ℤ)^5 ≤ s^n := by
        calc
          _ ≤ s^5 := by gcongr; omega
          _ ≤ _ := by gcongr
      linarith only [eq, small, large]
    rw [one, one_pow] at eq
    apply mul_ne_zero hx hy
    linarith only [congrArg (· ^ 2) eq, norm]
  · simp only [pow_one, one_mul] at le eq
    have small : x+y < 4 := by nlinarith only [le]
    have large : (3:ℤ)^4 * 1^n ≤ 3^(n-1) * s^n := by gcongr <;> omega
    rw [one_pow] at large
    linarith only [eq, small, large]

private theorem seven (coord : IsCoprime α.re α.im)
    (three : IsCoprime α.norm 3) (ne : α.norm ≠ 1) : 7 ≤ α.norm := by
  rw [Int.isCoprime_iff_gcd_eq_one] at coord three
  by_contra! h
  rcases α with ⟨a,b⟩
  obtain ⟨al,au,bl,bu⟩ : -2 ≤ a ∧ a ≤ 2 ∧ -2 ≤ b ∧ b ≤ 2 := by
    simp only [norm_def] at h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith only [h, sq_nonneg (2*a-b), sq_nonneg (2*b-a)]
  interval_cases a <;> interval_cases b <;> revert h coord three ne <;> decide

theorem exists_solution (hp : n.Prime) (hn : 5 ≤ n)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : 0 < z)
    (hc : IsCoprime x y) (eq : x^3 + y^3 = z^n) : Nonempty Solution := by
  have nd : ¬3 ∣ n := fun h => by have := (Nat.dvd_prime hp).mp h; omega
  obtain ⟨e,s,α,d,spl⟩ :=
    Eisenstein.split nd (hp.odd_of_ne_two (by omega)) hc hz eq
  refine ⟨⟨n,e,α,s,hp,hn,by have := d.e_le; omega, ?_, d.coprime, d.s_pos.ne', ?_⟩⟩
  · exact seven (coprime_coord d.coprime) d.coprime_three (not_isUnit d hn hx hy)
  · have sum := congrArg (Int.cast (R := Eisenstein)) d.sum_eq
    push_cast at sum
    rw [← sum, mul_add, ← mul_assoc, ← mul_pow, mul_neg_one, ← sqrtm3_star,
      ← star_pow, ← star_mul', ← spl]
    ext <;> simp [sq]; ring

theorem lift_omega {R : Type*} [CommRing R] {w : R} (h : w^2 + w + 1 = 0) :
    ∃ f : Eisenstein →+* R, f ω = w := by
  have eq : w * w = (-1:ℤ) • (1:R) + (-1:ℤ) • w := by
    simp; linear_combination h
  exact ⟨(QuadraticAlgebra.lift ⟨w,eq⟩).toRingHom, by simp⟩

theorem expand {R : Type*} [CommRing R] (f : Eisenstein →+* R) (z : Eisenstein) :
    f z = z.re + z.im * f ω := by
  conv_lhs =>
    rw [show z = (z.re : Eisenstein) + (z.im : Eisenstein) * ω from by ext <;> simp]
  simp

namespace Solution

variable (S : Solution)

theorem prod : S.X * S.Z =
    (((-1) ^ S.e * S.α.norm ^ S.n : ℤ) : Eisenstein) := by
  rw [Z, mul_left_comm, ← cast_norm, X, map_pow]
  push_cast
  rfl

theorem q_pos : 0 < S.α.norm := by have := S.big; omega

theorem cop_XZ : IsCoprime S.X S.Z := by
  have : IsCoprime S.X (star S.X) := by
    rw [X, star_pow]
    exact S.coprime.pow
  rcases S.case_e with e|e
  · simpa [Z, e]
  · simpa [Z, e] using this.neg_right

end Solution
end OAI.NumberTheory.Beal.TwoCubes
