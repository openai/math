module
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Ring

/-!
# Nilpotent bracket tests for coordinate support

Triangle identity and q-th-powering q-adically for two-entry columns.
-/

namespace OAI.NumberTheory.BSD.RADCOM

variable {R : Type*} [CommRing R]

/-- Determinant of two columns. -/
@[expose] public def brkt (x y : Bool → R) : R :=
  x false * y true - x true * y false

namespace brkt

variable {x y z : Bool → R} {a b k m n p q : ℕ}

public lemma neg (x y : Bool → R) : -brkt x y = brkt y x := by
  rw [brkt, brkt]
  ring

public lemma symm (h : brkt x y ^ k = 0) : brkt y x ^ k = 0 := by
  rw [← neg, ← neg_one_mul, mul_pow, h, mul_zero]

private lemma chainScaled {c : R} (h₁ : (c * brkt x y)^m = 0)
    (h₂ : brkt y z ^ n = 0) (h : m + n ≤ k) (i : Bool) :
    (c * y i * brkt x z)^k = 0 := by
  have he : c * y i * brkt x z = c * brkt x y * z i + brkt y z * (c * x i) := by
    cases i <;> unfold brkt <;> ring
  rw [he]
  apply (Commute.all ..).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero
  · rw [mul_pow, h₁, zero_mul]
  · rw [mul_pow, h₂, zero_mul]
  · omega

/-- Nilpotent brackets compose after multiplying by either entry of the intermediate column. -/
public lemma chain (h₁ : brkt x y ^ m = 0) (h₂ : brkt y z ^ n = 0)
    (h : m + n ≤ k) (i : Bool) :
    (y i * brkt x z)^k = 0 := by
  rw [← one_mul (y i)]
  exact chainScaled (by rw [one_mul, h₁]) h₂ h i

/-- After q-th powering, thickness is divided by q plus a loss from truncation.
In characteristic zero without this gain, use `brkt.pow`. -/
public lemma frobenius (hq : q.Prime) (hb : (q : R)^b = 0)
    (hx : brkt x y ^ (q * m) = 0) (hk : m + b ≤ k) :
    brkt (x ^ q) (y ^ q) ^ k = 0 := by
  simpa only [brkt, Pi.pow_apply, ← mul_pow] using
    (show ((x false * y true)^q - (x true * y false)^q)^k = 0 from aux hx)
where
  aux {u v : R} (h : (u - v)^(q * m) = 0) : (u^q - v^q)^k = 0 := by
    obtain ⟨r,he⟩ := exists_add_pow_prime_eq hq (u - v) v
    rw [sub_add_cancel] at he
    rw [he, add_right_comm, add_sub_cancel_right]
    apply (Commute.all ..).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero
    · rw [← pow_mul, h]
    · rw [mul_assoc, mul_assoc, mul_pow, hb, zero_mul]
    · omega

public lemma pow (hx : brkt x y ^ k = 0) (n : ℕ) :
    brkt (x ^ n) (y ^ n) ^ k = 0 := by
  obtain ⟨z,he⟩ : brkt x y ∣ brkt (x ^ n) (y ^ n) := by
    simp only [brkt, Pi.pow_apply, ← mul_pow]
    exact sub_dvd_pow_sub_pow ..
  rw [he, mul_pow, hx, zero_mul]

/-- Comparison and two alignments imply prime-field test. -/
public lemma primeTest (hq : q.Prime) (hb : (q : R)^b = 0)
    (hxy : brkt x (y ^ q) ^ a = 0)
    (hzx : brkt z x ^ m = 0)
    (hzy : brkt z y ^ (q * n) = 0)
    (hk : a + m + n + b ≤ k) (i j : Bool) :
    x i ^ k * (y j ^ (q * k) * brkt z (z ^ q) ^ k) = 0 := by
  rw [pow_mul, ← mul_assoc, ← mul_pow, ← mul_pow]
  exact chainScaled (chain hzx hxy le_rfl i)
    (frobenius hq hb (symm hzy) le_rfl) (by omega) j

/-- Prime-field test excludes any label y with Frobenius bracket a unit. -/
public lemma exclude (hu : IsUnit (brkt y (y ^ q)))
    (h : brkt y x ^ m = 0) (hφ : brkt x (x ^ q) ^ n = 0)
    (hk : (q+1) * (2 * m + n) ≤ k) (i : Bool) :
    x i ^ k = 0 := by
  apply pow_eq_zero_of_le hk
  rw [pow_mul]
  apply (hu.pow _).mul_left_eq_zero.mp
  rw [← mul_pow, pow_succ']
  exact chainScaled (chain h hφ le_rfl i) (pow (symm h) q) (by omega) i

end brkt
end OAI.NumberTheory.BSD.RADCOM
