module

public import OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation.Minimal
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.GroupTheory.Index
import OAI.ArithmeticGeometry.WeierstrassCurve.LocalPolynomial.MinimalEquation
import OAI.AlgebraicGeometry.EllipticCurve.AffinePoint.Cardinality

/-
The minimality and local polynomial used for comparison are
Mathlib's `IsMinimal` (B. Wang) and `localPolynomial` (T. Browning).
-/

@[expose] public noncomputable section

open IsLocalRing Polynomial WeierstrassCurve
open scoped Classical

namespace OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation

variable {R : Type*} [CommRing R]

section Reduction

variable [IsLocalRing R] (M : WeierstrassCurve R) (K : Type*) [Field K] [Algebra R K]

/-- Pointwise criterion for membership in the subgroup of nonsingular reduction. -/
def HasNonsingularReduction : (M.baseChange K).toAffine.Point → Prop
  | .zero => True
  | .some x y _ =>
    ∀ X Y : R, algebraMap R K X = x → algebraMap R K Y = y →
      (M.map (residue R)).toAffine.Nonsingular (residue R X) (residue R Y)

/-- The points of nonsingular reduction form a subgroup of index $n$. -/
def HasNonsingularReductionIndex (n : ℕ) : Prop :=
  ∃ H : AddSubgroup (M.baseChange K).toAffine.Point,
    (∀ P, P ∈ H ↔ HasNonsingularReduction M K P) ∧ H.index = n

theorem HasNonsingularReductionIndex.unique {M : WeierstrassCurve R}
    {K : Type*} [Field K] [Algebra R K] {m n : ℕ}
    (hm : HasNonsingularReductionIndex M K m)
    (hn : HasNonsingularReductionIndex M K n) : m = n := by
  obtain ⟨G, hG, rfl⟩ := hm
  obtain ⟨H, hH, rfl⟩ := hn
  congr 1
  ext x
  exact (hG x).trans (hH x).symm

/-- The Euler polynomial read from the nonsingular point count. -/
def pointPolynomial : ℤ[X] :=
  let q : ℤ := Nat.card (ResidueField R)
  let n : ℤ := Nat.card (M.map (residue R)).toAffine.Point
  if (M.map (residue R)).Δ = 0 then
    1 - C (q - n) * X
  else
    1 - C (q + 1 - n) * X + C q * X ^ 2

/-- In this expression both summands are nonnegative on $[0,1/q]$. -/
theorem pointPolynomial_eq_count_mul_X_add :
    pointPolynomial M =
      C (Nat.card (M.map (residue R)).toAffine.Point : ℤ) * X +
        (1 - C (Nat.card (ResidueField R) : ℤ) * X) *
          (if (M.map (residue R)).Δ = 0 then 1 else 1 - X) := by
  unfold pointPolynomial
  dsimp only
  split <;> simp only [map_sub, map_add, map_one] <;> ring

theorem pointPolynomial_center [Finite (ResidueField R)] :
    (pointPolynomial M).eval₂ (Int.castRingHom ℚ) (Nat.card (ResidueField R) : ℚ)⁻¹ =
      (Nat.card (M.map (residue R)).toAffine.Point : ℚ) / Nat.card (ResidueField R) := by
  have hq : (Nat.card (ResidueField R) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [pointPolynomial_eq_count_mul_X_add]
  simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_one, eval₂_sub]
  simp [hq, div_eq_mul_inv]

theorem eval₂_pointPolynomial_pos [Finite (ResidueField R)] {S : Type*} [CommRing S]
    [LinearOrder S] [IsStrictOrderedRing S] {t : S} (ht : 0 ≤ t)
    (hqt : (Nat.card (ResidueField R) : S) * t ≤ 1) :
    0 < (pointPolynomial M).eval₂ (Int.castRingHom S) t := by
  rw [pointPolynomial_eq_count_mul_X_add]
  obtain rfl | ht := ht.eq_or_lt
  · simp only [apply_ite]; split <;> simp
  have hq : 1 ≤ (Nat.card (ResidueField R) : S) := Nat.one_le_cast.mpr Nat.card_pos
  have h : t ≤ 1 := (le_mul_of_one_le_left ht.le hq).trans hqt
  simp only [eval₂_add, eval₂_sub, eval₂_one, eval₂_mul, eval₂_C, eval₂_X]
  simp only [map_natCast]
  apply add_pos_of_pos_of_nonneg (mul_pos (Nat.cast_pos.mpr Nat.card_pos) ht)
  apply mul_nonneg (sub_nonneg.mpr hqt)
  split <;> simp [sub_nonneg, h]

end Reduction

variable [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

variable (R) in
/-- The common index on minimal equations, when well-defined. -/
def tamagawaNumber (E : WeierstrassCurve K) : ℕ :=
  Classical.epsilon fun n => ∃ M : WeierstrassCurve R, IsMinimalFor M E ∧
    HasNonsingularReductionIndex M K n

theorem tamagawaNumber_eq_of_forall {E : WeierstrassCurve K} {n : ℕ}
    (h : ∀ M : WeierstrassCurve R, IsMinimalFor M E → HasNonsingularReductionIndex M K n) :
    tamagawaNumber R E = n := by
  have ex : ∃ m M, IsMinimalFor (R := R) M E ∧ HasNonsingularReductionIndex M K m := by
    obtain ⟨M, hm⟩ := exists_isMinimalFor R E
    exact ⟨n, M, hm, h M hm⟩
  obtain ⟨M, hM, hi⟩ := Classical.epsilon_spec ex
  exact hi.unique (h M hM)

theorem IsMinimalFor.localPolynomial_eq [Finite (ResidueField R)]
    {E : WeierstrassCurve K} [E.IsElliptic] {M : WeierstrassCurve R} (h : IsMinimalFor M E) :
    E.localPolynomial R = pointPolynomial M := by
  rw [pointPolynomial, localPolynomial_eq_quadraticEulerFactor,
    RingTheory.Polynomial.quadraticEulerFactor,
    h.isMinimalModel.localParameters_eq]
  split
  · rename_i hd
    rw [reductionParameters_of_discriminant_eq_zero _ hd]
    simp
  · rename_i hd
    rw [reductionParameters, ite_eq_left hd]

theorem IsMinimalFor.localPolynomial_center [Finite (ResidueField R)]
    {E : WeierstrassCurve K} [E.IsElliptic] {M : WeierstrassCurve R} (h : IsMinimalFor M E) :
    (E.localPolynomial R).eval₂ (Int.castRingHom ℚ) (Nat.card (ResidueField R) : ℚ)⁻¹ =
      (Nat.card (M.map (residue R)).toAffine.Point : ℚ) / Nat.card (ResidueField R) := by
  rw [h.localPolynomial_eq, pointPolynomial_center]

variable (R) in
theorem eval₂_localPolynomial_pos [Finite (ResidueField R)] (E : WeierstrassCurve K)
    [E.IsElliptic] {S : Type*} [CommRing S] [LinearOrder S] [IsStrictOrderedRing S] {t : S}
    (ht : 0 ≤ t) (hqt : (Nat.card (ResidueField R) : S) * t ≤ 1) :
    0 < (E.localPolynomial R).eval₂ (Int.castRingHom S) t := by
  obtain ⟨M, h⟩ := exists_isMinimalFor R E
  rw [h.localPolynomial_eq]
  exact eval₂_pointPolynomial_pos M ht hqt

variable (R) in
theorem localPolynomial_center_pos [Finite (ResidueField R)] (E : WeierstrassCurve K)
    [E.IsElliptic] :
    0 < (E.localPolynomial R).eval₂ (Int.castRingHom ℚ) (Nat.card (ResidueField R) : ℚ)⁻¹ :=
  eval₂_localPolynomial_pos R E (by positivity) (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')).le

variable (R) in
/-- The Tamagawa number and local polynomial agree with every minimal equation. -/
structure LocalFactorFormulas (E : WeierstrassCurve K) : Prop where
  exists_minimal : ∃ M : WeierstrassCurve R, IsMinimalFor M E
  hasIndex : ∀ M : WeierstrassCurve R,
    IsMinimalFor M E → HasNonsingularReductionIndex M K (tamagawaNumber R E)
  tamagawaNumber_pos : 0 < tamagawaNumber R E
  localPolynomial_eq : ∀ M : WeierstrassCurve R,
    IsMinimalFor M E → E.localPolynomial R = pointPolynomial M

end OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation

end
