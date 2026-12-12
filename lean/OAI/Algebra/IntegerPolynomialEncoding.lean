module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.BitIndices
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Integer polynomials for jet evaluation

A binary power polynomial represents an integer with controlled bit length.
Other univariate polynomials give selectors and approximate reciprocal and
division operations. The identities are expressed in terms of nilpotent
differences so they can be evaluated in truncated jet algebras.
-/

@[expose] public noncomputable section

namespace OAI.Algebra

open MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

abbrev UnivariateIntegerPolynomial := MvPolynomial Unit ℤ

variable {A : Type*} [CommRing A]

/-- Evaluate the univariate integer polynomial at a ring element. -/
def aevalUnivariate (x : A) : UnivariateIntegerPolynomial →ₐ[ℤ] A := aeval (fun _ => x)

@[simp] lemma aevalUnivariate_X (x : A) : aevalUnivariate x (X ()) = x :=
  aeval_X _ _

@[simp] lemma aevalUnivariate_C (x : A) (z : ℤ) : aevalUnivariate x (C z) = z := by
  simp [aevalUnivariate]

/-! ## Binary -/

/-- Binary digit polynomial representing 2^m. Truncate the
binomial expansion of ((2−X) + X)^m. -/
def binaryPowerPolynomial (R m : ℕ) : UnivariateIntegerPolynomial :=
  ∑ i ∈ Finset.range (min R (m+1)), (C 2 - X () : UnivariateIntegerPolynomial) ^ i * X () ^ (m - i) * C (m.choose i : ℤ)

variable {R m : ℕ} {x : A}

lemma aeval_binaryPowerPolynomial (hx : (2-x)^R = 0) :
    aevalUnivariate x (binaryPowerPolynomial R m) = 2 ^ m := by
  simp only [binaryPowerPolynomial, map_sum, map_mul, map_pow, map_sub, aevalUnivariate_C, aevalUnivariate_X,
    Int.cast_ofNat, Int.cast_natCast]
  conv_rhs => rw [← sub_add_cancel 2 x, add_pow]
  refine Finset.sum_subset (Finset.range_mono (min_le_right ..)) fun i hi hi' => ?_
  rw [Finset.mem_range] at hi hi'
  rw [pow_eq_zero_of_le (show R ≤ i by omega) hx, zero_mul, zero_mul]

lemma totalDegree_binaryPowerPolynomial_le : (binaryPowerPolynomial R m).totalDegree ≤ m := by
  refine totalDegree_finsetSum_le fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have lin : (C 2 - X () : UnivariateIntegerPolynomial).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by rw [totalDegree_C, totalDegree_X]; decide)
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, add_zero]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X_pow]
  refine (Nat.add_le_add_right ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left i lin)) _).trans ?_
  omega

lemma norm_sum_le_card_mul {E ι : Type*} [SeminormedAddCommGroup E] {s : Finset ι}
    {f : ι → E} {a b : ℝ} (hs : s.card ≤ a) (hb : 0 ≤ b) (h : ∀ i ∈ s, ‖f i‖ ≤ b) :
    ‖∑ i ∈ s, f i‖ ≤ a * b := by
  apply (norm_sum_le_of_le _ h).trans
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs hb

lemma norm_pow_le_of_le {E : Type*} [SeminormedRing E] [NormOneClass E] {p : E} {a : ℝ} {i r : ℕ}
    (hp : ‖p‖ ≤ a) (ha : 1 ≤ a) (h : i ≤ r) : ‖p ^ i‖ ≤ a ^ r :=
  (norm_pow_le _ _).trans <| (pow_le_pow_left₀ (norm_nonneg _) hp i).trans (pow_le_pow_right₀ ha h)

lemma norm_X_pow_le (i : ℕ) : ‖(X () : UnivariateIntegerPolynomial) ^ i‖ ≤ 1 := by
  simpa only [norm_X, one_pow] using norm_pow_le (X () : UnivariateIntegerPolynomial) i

lemma norm_C_natCast (m : ℕ) : ‖(C m : UnivariateIntegerPolynomial)‖ = m := by
  rw [norm_C]
  simp

variable {N : ℕ}

lemma norm_binaryPowerPolynomial_le (hm : m ≤ N) :
    ‖binaryPowerPolynomial R m‖ ≤ R * (3 ^ R * (N+1 : ℝ) ^ R) := by
  unfold binaryPowerPolynomial
  refine norm_sum_le_card_mul (by rw [Finset.card_range]; exact Nat.cast_le.mpr (min_le_left ..))
    (by positivity) fun i hi => ?_
  have hiR := (Finset.mem_range.mp hi).le.trans (min_le_left ..)
  refine norm_mul_le_of_le ?_ ?_
  · have lin : ‖(C 2 - X () : UnivariateIntegerPolynomial)‖ ≤ 3 :=
      (norm_sub_le _ _).trans (by rw [norm_C, norm_X]; norm_num [Int.norm_eq_abs])
    simpa only [mul_one] using norm_mul_le_of_le
      (norm_pow_le_of_le lin (by norm_num) hiR) (norm_X_pow_le (m-i))
  · rw [norm_C_natCast]
    exact_mod_cast (Nat.choose_le_pow _ _).trans <| (Nat.pow_le_pow_left
      (hm.trans (Nat.le_succ N)) i).trans (Nat.pow_le_pow_right (Nat.succ_pos N) hiR)

def integerEncodingNormBound (R N : ℕ) : ℝ := N * (R * (3 ^ R * (N+1 : ℝ) ^ R))

lemma integerEncodingNormBound_nonneg (R N) : 0 ≤ integerEncodingNormBound R N := by unfold integerEncodingNormBound; positivity

structure RepresentsInteger (R N : ℕ) (z : ℤ) (f : UnivariateIntegerPolynomial) : Prop where
  degree : f.totalDegree ≤ N
  norm : ‖f‖ ≤ integerEncodingNormBound R N
  aeval_eq {A : Type} [CommRing A] (x : A) (hx : (2-x)^R = 0) : aevalUnivariate x f = z

def naturalEncoding (R m : ℕ) : UnivariateIntegerPolynomial :=
  ∑ i ∈ m.bitIndices.toFinset, binaryPowerPolynomial R i

lemma representsInteger_naturalEncoding (hm : m < 2 ^ N) : RepresentsInteger R N m (naturalEncoding R m) := by
  have hs : m.bitIndices.toFinset ⊆ Finset.range N := fun i hi =>
    Finset.mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hi)).trans_lt hm))
  constructor
  · exact totalDegree_finsetSum_le fun i hi =>
      totalDegree_binaryPowerPolynomial_le.trans (Finset.mem_range.mp (hs hi)).le
  · have hcard := Finset.card_le_card hs
    rw [Finset.card_range] at hcard
    exact norm_sum_le_card_mul (Nat.cast_le.mpr hcard) (by positivity)
      (fun i hi => norm_binaryPowerPolynomial_le (Finset.mem_range.mp (hs hi)).le)
  · intro A _ x hx
    simp only [naturalEncoding, map_sum, aeval_binaryPowerPolynomial hx, Int.cast_natCast]
    simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n : A)) (Finset.sum_toFinset_bitIndices_two_pow m)

def integerEncoding (R : ℕ) (z : ℤ) : UnivariateIntegerPolynomial :=
  if 0 ≤ z then naturalEncoding R z.natAbs else -naturalEncoding R z.natAbs

lemma representsInteger_integerEncoding (z : ℤ) (hz : ‖z‖ < (2:ℝ) ^ N) : RepresentsInteger R N z (integerEncoding R z) := by
  rw [Int.norm_eq_abs] at hz
  have hlt : z.natAbs < 2 ^ N := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    simpa using hz
  have h := representsInteger_naturalEncoding (R := R) hlt
  unfold integerEncoding
  split <;> rename_i hsgn
  · rwa [Int.natCast_natAbs, abs_of_nonneg hsgn] at h
  rw [Int.natCast_natAbs, abs_of_neg (not_le.mp hsgn)] at h
  exact ⟨by simpa using h.degree, by simpa using h.norm,
    fun x hx => by simp [h.aeval_eq x hx]⟩

/-! ## Panel -/

/-- For R positive: zero constant term; nilpotently 1 near 1 and nilpotently 0 near 2. -/
def selectorPolynomial (R : ℕ) : UnivariateIntegerPolynomial :=
  (X () * (C 2 - X ()) * ∑ i ∈ Finset.range R, ((1 - X ()) ^ 2) ^ i) ^ R

lemma aeval_selectorPolynomial_one (hx : (1-x)^R = 0) : aevalUnivariate x (selectorPolynomial R) = 1 := by
  simp only [selectorPolynomial, map_pow, map_mul, aevalUnivariate_X, map_sub, aevalUnivariate_C, Int.cast_ofNat,
    map_sum, map_one]
  rw [show x * (2 - x) = 1 - (1-x)^2 by ring, mul_comm, geom_sum_mul_neg,
    pow_right_comm, hx]
  simp

lemma aeval_selectorPolynomial_two (hx : (2-x)^R = 0) : aevalUnivariate x (selectorPolynomial R) = 0 := by
  simp only [selectorPolynomial, map_pow, map_mul, aevalUnivariate_X, map_sub, aevalUnivariate_C, Int.cast_ofNat]
  rw [mul_pow, mul_pow, hx, mul_zero, zero_mul]

lemma constantCoeff_selectorPolynomial (hR : R ≠ 0) : (selectorPolynomial R).coeff 0 = 0 := by
  change constantCoeff (selectorPolynomial R) = 0
  simp [selectorPolynomial, hR]

/-! ## Denominator -/

def reciprocalPolynomial (R D : ℕ) : UnivariateIntegerPolynomial :=
  X () * ∑ i ∈ Finset.range R, (1 - C (D:ℤ) * X ()) ^ i

variable {D : ℕ}

lemma aeval_reciprocalPolynomial (hx : (1 - (D:A)*x)^R = 0) :
    (D:A) * aevalUnivariate x (reciprocalPolynomial R D) = 1 := by
  simp only [reciprocalPolynomial, map_mul, aevalUnivariate_X, map_sum, map_pow, map_sub, map_one,
    aevalUnivariate_C, Int.cast_natCast]
  have h := geom_sum_mul_neg (1 - (D:A)*x) R
  rw [hx, sub_zero, sub_sub_cancel] at h
  rw [← mul_assoc, mul_comm]
  exact h

lemma totalDegree_reciprocalPolynomial_le : (reciprocalPolynomial R D).totalDegree ≤ 1 + R := by
  have hlin : (1 - C (D:ℤ) * X () : UnivariateIntegerPolynomial).totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ((totalDegree_mul _ _).trans ?_))
    · simp
    rw [totalDegree_C, totalDegree_X]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  apply Nat.add_le_add_left
  refine totalDegree_finsetSum_le fun i hi =>
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hlin)).trans ?_
  simpa using (Finset.mem_range.mp hi).le

lemma norm_reciprocalPolynomial_le : ‖reciprocalPolynomial R D‖ ≤ R * (1 + (D:ℝ)) ^ R := by
  have h : ‖(1 - C (D:ℤ) * X () : UnivariateIntegerPolynomial)‖ ≤ 1 + (D:ℝ) := by
    apply (norm_sub_le _ _).trans
    rw [norm_one]
    refine add_le_add_right ((norm_mul_le _ _).trans ?_) _
    rw [norm_C_natCast, norm_X, mul_one]
  apply (norm_mul_le _ _).trans
  rw [norm_X, one_mul]
  exact norm_sum_le_card_mul (by rw [Finset.card_range]) (by positivity) fun _ hi =>
    norm_pow_le_of_le h (le_add_of_nonneg_right (by positivity)) (Finset.mem_range.mp hi).le

/-! ## Discount -/

/-- Represents X^R / d near positive H divisible by d. -/
def integerDivisionPolynomial (R H d : ℕ) : UnivariateIntegerPolynomial :=
  C ((H / d : ℕ) : ℤ) *
    ∑ i ∈ Finset.range R, X () ^ i * (X () - C (H:ℤ)) ^ (R - 1 - i)

variable {H d : ℕ}

lemma aeval_integerDivisionPolynomial (hd : d ∣ H) (hx : (x-(H:A))^R = 0) :
    (d:A) * aevalUnivariate x (integerDivisionPolynomial R H d) = x ^ R := by
  simp only [integerDivisionPolynomial, map_mul, aevalUnivariate_C, Int.cast_natCast, map_sum, map_pow, aevalUnivariate_X, map_sub]
  rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hd]
  have h := geom_sum₂_mul x (x-H) R
  rw [hx, sub_zero, sub_sub_cancel] at h
  rw [mul_comm]
  exact h

lemma totalDegree_integerDivisionPolynomial_le : (integerDivisionPolynomial R H d).totalDegree ≤ R := by
  have lin : (X () - C (H:ℤ) : UnivariateIntegerPolynomial).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by rw [totalDegree_X, totalDegree_C]; decide)
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  refine totalDegree_finsetSum_le fun i hi => ?_
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X_pow]
  refine (Nat.add_le_add_left ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ lin)) i).trans ?_
  have := Finset.mem_range.mp hi
  omega

def integerDivisionNormBound (R H : ℕ) : ℝ := H * (R * (1 + (H:ℝ)) ^ R)

lemma integerDivisionNormBound_nonneg (R H) : 0 ≤ integerDivisionNormBound R H := by unfold integerDivisionNormBound; positivity

lemma norm_integerDivisionPolynomial_le : ‖integerDivisionPolynomial R H d‖ ≤ integerDivisionNormBound R H := by
  have lin : ‖(X () - C (H:ℤ) : UnivariateIntegerPolynomial)‖ ≤ 1 + (H:ℝ) :=
    (norm_sub_le _ _).trans (by rw [norm_X, norm_C_natCast])
  refine norm_mul_le_of_le ?_ (norm_sum_le_card_mul (by rw [Finset.card_range]) (by positivity) ?_)
  · rw [norm_C_natCast]
    exact Nat.cast_le.mpr (Nat.div_le_self ..)
  · intro i _
    simpa only [one_mul] using norm_mul_le_of_le (norm_X_pow_le i)
      (norm_pow_le_of_le lin (le_add_of_nonneg_right (by positivity)) (show R - 1 - i ≤ R by omega))

end OAI.Algebra
