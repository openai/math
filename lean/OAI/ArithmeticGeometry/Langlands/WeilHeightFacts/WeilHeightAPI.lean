module

public import OAI.NumberTheory.Langlands.WeilHeight
public import OAI.NumberTheory.Langlands.PlaceAbsoluteValues
public import Mathlib.NumberTheory.NumberField.House

/-!
# Facts about the absolute logarithmic Weil height (theorem interface)

Use `variable [WeilHeightFacts]` and open `OAI.ArithmeticGeometry.Langlands.WeilHeightFacts` for
these lemmas.
-/

public section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open _root_.NumberField Real

class WeilHeightFacts : Prop where
  projHeight_eq {E : Type} [Field E] [NumberField E]
    {ι : Type} [Finite ι] (x : ι → E) :
    projHeight x = Height.logHeight x / Module.finrank ℚ E
  projHeight_map {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {ι : Type} [Finite ι] (f : K →+* L) (x : ι → K) :
    projHeight (f ∘ x) = projHeight x

  weilHeight_eq {E : Type} [Field E] [NumberField E] (x : E) :
    weilHeight x = Height.logHeight₁ x / Module.finrank ℚ E
  weilHeight_map {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) (x : K) : weilHeight (f x) = weilHeight x

  weilHeight_nonneg {K : Type} [Field K] [CharZero K] (x : K) : 0 ≤ weilHeight x
  weilHeight_zero {K : Type} [Field K] [CharZero K] : weilHeight (0 : K) = 0
  weilHeight_one {K : Type} [Field K] [CharZero K] : weilHeight (1 : K) = 0
  weilHeight_rat (x : ℚ) : weilHeight x = log ↑(max x.num.natAbs x.den)
  weilHeight_natCast {K : Type} [Field K] [CharZero K] (n : ℕ) :
    weilHeight (n : K) = log n
  weilHeight_inv {K : Type} [Field K] [CharZero K] (x : K) :
    weilHeight x⁻¹ = weilHeight x
  weilHeight_neg {K : Type} [Field K] [CharZero K] (x : K) :
    weilHeight (-x) = weilHeight x
  weilHeight_pow {K : Type} [Field K] [CharZero K] (x : K) (n : ℕ) :
    weilHeight (x ^ n) = n * weilHeight x
  weilHeight_mul_le {K : Type} [Field K] [CharZero K] {x y : K}
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    weilHeight (x * y) ≤ weilHeight x + weilHeight y
  weilHeight_div_le {K : Type} [Field K] [CharZero K] {x y : K}
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    weilHeight (x / y) ≤ weilHeight x + weilHeight y
  weilHeight_add_le {K : Type} [Field K] [CharZero K] {x y : K}
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    weilHeight (x + y) ≤ weilHeight x + weilHeight y + log 2
  weilHeight_sub_le {K : Type} [Field K] [CharZero K] {x y : K}
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    weilHeight (x - y) ≤ weilHeight x + weilHeight y + log 2
  weilHeight_prod_le {K : Type} [Field K] [CharZero K]
    {ι : Type} (s : Finset ι) (x : ι → K) (hx : ∀ i ∈ s, IsAlgebraic ℚ (x i)) :
    weilHeight (∏ i ∈ s, x i) ≤ ∑ i ∈ s, weilHeight (x i)
  weilHeight_sum_le {K : Type} [Field K] [CharZero K]
    {ι : Type} (s : Finset ι) (x : ι → K) (hx : ∀ i ∈ s, IsAlgebraic ℚ (x i)) :
    weilHeight (∑ i ∈ s, x i) ≤ (∑ i ∈ s, weilHeight (x i)) + log s.card

  weilHeight_denom {K : Type} [Field K] [CharZero K] {x : K} (hx : IsAlgebraic ℚ x) :
    ∃ n : ℕ, 0 < n ∧ n ≤ exp ((minpoly ℚ x).natDegree * weilHeight x) ∧
      IsIntegral ℤ ((n : K) * x)
  weilHeight_denomIdeal {E : Type} [Field E] [NumberField E] (x : E) :
    ∃ I : Ideal (𝓞 E), I ≠ ⊥ ∧
      (∀ y : 𝓞 E, y ∈ I ↔ IsIntegral ℤ (x * (y : E))) ∧
      (log I.absNorm + ∑ σ : E →+* ℂ, log (max 1 ‖σ x‖)) = Module.finrank ℚ E * weilHeight x

  house_le_weilHeight {E : Type} [Field E] [NumberField E] (x : E) :
    house x ≤ exp (Module.finrank ℚ E * weilHeight x)
  weilHeight_le_house {E : Type} [Field E] [NumberField E] {x : E} (hx : IsIntegral ℤ x) :
    weilHeight x ≤ log (max 1 (house x))

  log_abv_le_weilHeight {K : Type} [Field K] [CharZero K] (a : AbsoluteValue K ℝ)
    (v : Place ℚ) (ha : ∀ q : ℚ, a q = v.abv q) {x : K} (hx : IsAlgebraic ℚ x) :
    |log (a x)| ≤ (minpoly ℚ x).natDegree * weilHeight x
  place_le_weilHeight {E : Type} [Field E] [NumberField E] (v : Place E) (x : E) :
    |log (v.abv x)| ≤ Module.finrank ℚ E * weilHeight x

  weilHeight_root_le {K : Type} [Field K] [CharZero K]
    (p : Polynomial K) (hp : p ≠ 0) (ha : ∀ i, IsAlgebraic ℚ (p.coeff i))
    {x : K} (hx : p.IsRoot x) :
    IsAlgebraic ℚ x ∧ weilHeight x ≤ (∑ i ∈ p.support, weilHeight (p.coeff i)) + log 2

end OAI.ArithmeticGeometry.Langlands
