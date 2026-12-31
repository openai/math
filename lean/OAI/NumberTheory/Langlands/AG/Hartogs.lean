module

public import OAI.NumberTheory.Langlands.AG.Away
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# A Hartogs lemma

For a ring and a family of regular elements, including a regular pair:
a function defined where any one of the elements is invertible comes
from an element of the ring. We will use this with variables, to extend
functions on punctured affine space.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Hartogs

variable {k : Type} [CommRing k] {R A : CommAlgCat.{0} k}
  {ι : Type*} (s : ι → R)

lemma injective_toAway (x : R) (hx : IsRegular x) :
    Function.Injective (toAway x) :=
  IsLocalization.injective (AwayAlg x)
    (Submonoid.powers_le.mpr hx.mem_nonZeroDivisors)

/-- Some chart. -/
abbrev Open (φ : R ⟶ A) : Prop := ∃ i, IsUnit (φ (s i))

variable (f : ∀ {A} (φ : R ⟶ A), Open s φ → A)
  (nat : ∀ {A B} (φ : R ⟶ A) (ψ : A ⟶ B) (h : Open s φ)
    (h' : Open s (φ ≫ ψ)), ψ (f φ h) = f (φ ≫ ψ) h')

/-- Fraction expression on a chart. -/
def Denom (i : ι) (n : ℕ) (p : R) : Prop :=
  ∀ ⦃A⦄ (φ : R ⟶ A) (h : IsUnit (φ (s i))),
    φ p = f φ ⟨i, h⟩ * φ (s i) ^ n

include nat in
lemma exists_denom (i : ι) : ∃ n p, Denom s (@f) i n p := by
  let x := s i
  have h : Open s (toAway x) := ⟨i, isUnit_toAway x⟩
  obtain ⟨n, p, e⟩ := IsLocalization.Away.surj x (f (toAway x) h)
  refine ⟨n, p, ?_⟩
  intro A φ hu
  obtain ⟨ψ, rfl⟩ := exists_liftAway x φ hu
  change f (toAway x) h * (toAway x) x ^ n = (toAway x) p at e
  rw [← nat _ _ h, CommAlgCat.comp_apply, ← e, map_mul, map_pow]
  rfl

variable (hr : ∀ i, IsRegular (s i))

include hr in
lemma cross {i j : ι} {n m : ℕ} {p q : R}
    (hp : Denom s (@f) i n p) (hq : Denom s (@f) j m q) :
    p * s j ^ m = q * s i ^ n := by
  let φ := toAway (s i * s j)
  have u : IsUnit (φ (s i) * φ (s j)) := by
    rw [← map_mul]
    exact isUnit_toAway _
  have ui := isUnit_of_mul_isUnit_left u
  have uj := isUnit_of_mul_isUnit_right u
  exact injective_toAway _ ((hr i).mul (hr j)) (by
    rw [map_mul, map_mul, map_pow, map_pow, hp φ ui, hq φ uj, mul_right_comm])

include nat hr in
lemma exists_denom_zero (i j : ι)
    (pair : ∀ p : R, s i ∣ p * s j → s i ∣ p) :
    ∃ p, Denom s (@f) i 0 p := by
  have pair' (m : ℕ) (p : R) (h : s i ∣ p * s j ^ m) : s i ∣ p := by
    induction m with
    | zero => simpa using h
    | succ m ih =>
      rw [pow_succ, ← mul_assoc] at h
      exact ih (pair _ h)
  obtain ⟨m, q, hq⟩ := exists_denom s (@f) nat j
  obtain ⟨n, p, hp⟩ := exists_denom s (@f) nat i
  induction n generalizing p with
  | zero => exact ⟨p, hp⟩
  | succ n ih =>
    have hdvd : s i ∣ p := by
      apply pair' m
      rw [cross s (@f) hr hp hq, pow_succ, ← mul_assoc]
      exact dvd_mul_left _ _
    obtain ⟨p, rfl⟩ := hdvd
    refine ih p ?_
    intro A φ hu
    apply hu.mul_right_cancel
    rw [mul_comm (φ p), ← map_mul, hp φ hu, pow_succ, mul_assoc]

include nat hr in
lemma extends_of_pair (i j : ι)
    (pair : ∀ p : R, s i ∣ p * s j → s i ∣ p) :
    ∃ p : R, ∀ ⦃A⦄ (φ : R ⟶ A) (h : Open s φ), φ p = f φ h := by
  obtain ⟨p, hp⟩ := exists_denom_zero s (@f) nat hr i j pair
  refine ⟨p, ?_⟩
  rintro A φ ⟨l, hu⟩
  obtain ⟨m, q, hq⟩ := exists_denom s (@f) nat l
  apply (hu.pow m).mul_right_cancel
  rw [← map_pow, ← map_mul, cross s (@f) hr hp hq, pow_zero, mul_one, hq φ hu, map_pow]

open MvPolynomial

lemma pair_X {S : Type*} [CommRing S] {i j : ι} (h : i ≠ j)
    (p : MvPolynomial ι S) (hd : X i ∣ p * X j) :
    X i ∣ p := by
  classical
  let g : MvPolynomial ι S →ₐ[S] MvPolynomial ι S :=
    aeval (fun l => if l = i then 0 else X l)
  have hd' (q) : X i ∣ q - g q := by
    induction q using MvPolynomial.induction_on with
    | C a => simp [g]
    | add _ _ ih ih' =>
      rw [map_add, add_sub_add_comm]
      exact dvd_add ih ih'
    | mul_X q l ih =>
      rw [map_mul]
      by_cases hl : l = i
      · simp [g, hl]
      · rw [show g (X l) = X l by simp [g, hl], ← sub_mul]
        exact dvd_mul_of_dvd_left ih _
  have hg : g p = 0 := by
    apply (isRegular_X (n := j)).right
    rcases hd with ⟨q, hq⟩
    have e := congrArg g hq
    simpa [g, h.symm] using e
  simpa only [hg, sub_zero] using hd' p

end Hartogs

end OAI.NumberTheory.Langlands.AG
