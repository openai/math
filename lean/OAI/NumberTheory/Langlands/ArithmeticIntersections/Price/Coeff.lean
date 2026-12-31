module

public import OAI.NumberTheory.Langlands.FinPlace.InertiaNum
public import OAI.NumberTheory.Langlands.PlacesFrobenius

import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Contact coefficient of two legs

Paper 1, `price:coeff`. Given here at **source time zero**; at source time x
multiply by exp(x). Natural log units, so the logPrime p factor is included.
The diagonal is assigned zero (this placeholder doesn't serve as a depth for
comparing distinct legs).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  (v : FinPlace K)

/-- Orbit condition, target `j` pitches forward of source. -/
def Matched (j : ℤ) (g h : Gal(K/ℚ)) : Prop :=
  g⁻¹ * h * (v.arFrob ℚ ^ j)⁻¹ ∈ v.inertia ℚ

open Classical in
/-- Contact coefficient, source time 0. -/
def coeff (j : ℤ) (g h : Gal(K/ℚ)) : ℝ :=
  if Matched v j g h then
    if j = 0 then
      logPrime v.p * v.inertiaNum (g⁻¹ * h)
    else
      logPrime v.p * min 1 (Real.exp (j * logPrime v.p)) / (v.ramIdx ℚ : ℝ)
  else 0

@[simp] lemma matched_zero (g h : Gal(K/ℚ)) : Matched v 0 g h ↔ g⁻¹ * h ∈ v.inertia ℚ := by
  simp [Matched]

lemma matched_frob (j : ℤ) (g : Gal(K/ℚ)) : Matched v j g (g * v.arFrob ℚ ^ j) := by
  simp [Matched]

@[simp] lemma coeff_self (g : Gal(K/ℚ)) : coeff v 0 g g = 0 := by
  simp [coeff]

lemma coeff_nonneg (j : ℤ) (g h : Gal(K/ℚ)) : 0 ≤ coeff v j g h := by
  have hl := logPrime_pos v.p
  have hτ := v.inertiaNum_nonneg (g⁻¹ * h)
  unfold coeff
  split_ifs <;> positivity

variable {v} {j : ℤ} {g h : Gal(K/ℚ)}

lemma Matched.coeff_zero (hm : Matched v 0 g h) :
    coeff v 0 g h = logPrime v.p * v.inertiaNum (g⁻¹ * h) := by
  rw [coeff, ite_eq_left hm, ite_eq_left rfl]

lemma Matched.coeff_nonzero_shift (hm : Matched v j g h) (hj : j ≠ 0) :
    coeff v j g h =
      logPrime v.p * min 1 (Real.exp (j * logPrime v.p)) / (v.ramIdx ℚ : ℝ) := by
  rw [coeff, ite_eq_left hm, ite_eq_right hj]

lemma Matched.coeff_pos_shift (hm : Matched v j g h) (hj : 0 < j) :
    coeff v j g h = logPrime v.p / (v.ramIdx ℚ : ℝ) := by
  have hl := logPrime_pos v.p
  rw [hm.coeff_nonzero_shift hj.ne', min_eq_left (Real.one_le_exp (by positivity)), mul_one]

lemma coeff_off (hm : ¬Matched v j g h) : coeff v j g h = 0 := by
  rw [coeff, ite_eq_right hm]

lemma matched_unram (hv : v.ramIdx ℚ = 1) :
    Matched v j g h ↔ h = g * v.arFrob ℚ ^ j := by
  rw [← v.card_inertia ℚ, Subgroup.card_eq_one] at hv
  rw [Matched, hv, Subgroup.mem_bot, mul_inv_eq_one, inv_mul_eq_iff_eq_mul]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
