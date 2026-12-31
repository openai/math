module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Overlap
public import OAI.NumberTheory.Langlands.FinPlace.Row
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Contacts: elementary properties
-/

public section

open Real Set

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {v : FinPlace K} {i j : ℤ} {g h h' : Gal(K/ℚ)}
  {x y z : TimeGroup Gal(K/ℚ)}

lemma matched_iff_frobPow : Matched v i g h ↔ v.IsFrobPow (g⁻¹ * h) i := by
  rw [Matched, v.isFrobPow_iff, zpow_neg]

lemma Matched.symm (hm : Matched v i g h) : Matched v (-i) h g := by
  rw [matched_iff_frobPow] at *
  simpa using hm.inv

lemma Matched.trans (hm : Matched v i g h) (hm' : Matched v j h h') : Matched v (i + j) g h' := by
  rw [matched_iff_frobPow] at *
  simpa [mul_assoc] using hm.mul hm'

lemma matched_neg : Matched v (-i) g h ↔ Matched v i h g :=
  ⟨fun hm => neg_neg i ▸ hm.symm, fun hm => hm.symm⟩

lemma matched_iff_row :
    Matched v i g h ↔ v.row h⁻¹ = (v.step ^ i) (v.row g⁻¹) := by
  rw [FinPlace.row_eq_step_iff, inv_inv, ← matched_iff_frobPow, matched_neg]

lemma Orbit.refl (v : FinPlace K) (x) : Orbit v x x :=
  ⟨0, by simp, by simp⟩

lemma Orbit.symm : Orbit v x y → Orbit v y x
  | ⟨i, hi, hm⟩ => ⟨-i, by rw [hi]; push_cast; ring, hm.symm⟩

lemma Orbit.trans : Orbit v x y → Orbit v y z → Orbit v x z
  | ⟨i, hi, hm⟩, ⟨j, hj, hm'⟩ =>
    ⟨i + j, by rw [hj, hi]; push_cast; ring, hm.trans hm'⟩

lemma int_mul_unique {L a b : ℝ} (hL : 0 < L) (hi : b = a + i * L) (hj : b = a + j * L) :
    i = j := by
  exact_mod_cast mul_right_cancel₀ hL.ne' (add_left_cancel (hi.symm.trans hj))

lemma orbit_iff_matched (hxy : y.1.toAdd = x.1.toAdd + i * logPrime v.p) :
    Orbit v x y ↔ Matched v i x.2 y.2 :=
  ⟨fun ⟨_, hj, hm⟩ => (int_mul_unique (logPrime_pos _) hj hxy) ▸ hm,
    fun hm => ⟨_, hxy, hm⟩⟩

lemma coeff_swap (v : FinPlace K) (i : ℤ) (g h : Gal(K/ℚ)) :
    coeff v i g h = exp (i * logPrime v.p) * coeff v (-i) h g := by
  by_cases hm : Matched v i g h
  · by_cases hi : i = 0
    · subst i
      have h' : Matched v 0 h g := by simpa using hm.symm
      rw [neg_zero, hm.coeff_zero, h'.coeff_zero, ← v.inertiaNum_inv]
      simp
    · rw [hm.coeff_nonzero_shift hi, hm.symm.coeff_nonzero_shift (neg_ne_zero.mpr hi)]
      have hmin (t : ℝ) : min 1 (exp t) = exp t * min 1 (exp (-t)) := by
        rw [mul_min_of_nonneg _ _ (exp_pos t).le, ← exp_add, add_neg_cancel,
          exp_zero, mul_one, min_comm]
      rw [Int.cast_neg, neg_mul, hmin]
      ring
  · rw [coeff_off hm, coeff_off (matched_neg.not.mpr hm), mul_zero]

lemma contact_eq (hxy : y.1.toAdd = x.1.toAdd + i * logPrime v.p) :
    contact v x y = exp x.1.toAdd * coeff v i x.2 y.2 := by
  rw [contact]
  split
  · rename_i h
    rw [int_mul_unique (logPrime_pos _) h.choose_spec hxy]
  · rename_i h
    exact (h ⟨i, hxy⟩).elim

lemma contact_off (h : ¬Orbit v x y) : contact v x y = 0 := by
  rw [contact]
  split
  · rename_i he
    rw [coeff_off ((orbit_iff_matched he.choose_spec).not.mp h), mul_zero]
  · rfl

variable (v x y)

@[simp] lemma contact_self : contact v x x = 0 := by
  rw [contact_eq (i := 0) (by simp), coeff_self, mul_zero]

lemma contact_nonneg : 0 ≤ contact v x y := by
  rw [contact]
  split
  · exact mul_nonneg (exp_pos _).le (coeff_nonneg ..)
  · exact le_rfl

lemma contact_comm : contact v x y = contact v y x := by
  by_cases h : Orbit v x y
  · obtain ⟨i, hi, _⟩ := h
    have hy : x.1.toAdd = y.1.toAdd + ↑(-i) * logPrime v.p := by rw [hi]; push_cast; ring
    rw [contact_eq hi, contact_eq hy, coeff_swap, hi, exp_add, mul_assoc]
  · rw [contact_off h, contact_off (mt Orbit.symm h)]

lemma overlap_nonneg (a b : Profile Gal(K/ℚ)) : 0 ≤ overlap v a b :=
  MeasureTheory.integral_nonneg fun z => mul_nonneg (a.nonneg _)
    (tsum_nonneg fun z' => mul_nonneg (b.nonneg _) (contact_nonneg v z z'))

variable {v x y} {a b : Profile Gal(K/ℚ)}

lemma overlap_zero (h : ∀ z z', a z ≠ 0 → b z' ≠ 0 → Orbit v z z' → z = z') :
    overlap v a b = 0 := by
  have he (z) : a z * (∑' z', b z' * contact v z z') = 0 := by
    by_cases hz : a z = 0
    · rw [hz, zero_mul]
    have ht (z') : b z' * contact v z z' = 0 := by
      by_cases hz' : b z' = 0
      · rw [hz', zero_mul]
      by_cases ho : Orbit v z z'
      · rw [h z z' hz hz' ho, contact_self, mul_zero]
      · rw [contact_off ho, mul_zero]
    simp only [ht, tsum_zero, mul_zero]
  simp only [overlap, he, MeasureTheory.integral_zero]

lemma ThinOrbits.overlap_self (h : ThinOrbits v a) : overlap v a a = 0 :=
  overlap_zero fun z z' hz hz' ho => h z z' ho hz hz'

lemma int_eq_zero_of_close {L a b : ℝ} (h : |b - a| < L) (hi : b = a + i * L) : i = 0 := by
  have hL : 0 < L := (abs_nonneg _).trans_lt h
  rw [hi, add_sub_cancel_left, abs_mul, abs_of_pos hL] at h
  have : |(i : ℝ)| < 1 := (mul_lt_mul_iff_left₀ hL).mp (by simpa only [one_mul] using h)
  have : |i| < 1 := by exact_mod_cast this
  rw [abs_lt] at this
  omega

lemma Orbit.close (ho : Orbit v x y) (h : |y.1.toAdd - x.1.toAdd| < logPrime v.p) :
    x.1 = y.1 ∧ x.2⁻¹ * y.2 ∈ v.inertia ℚ := by
  obtain ⟨i, hi, hm⟩ := ho
  obtain rfl := int_eq_zero_of_close h hi
  simp only [Int.cast_zero, zero_mul, add_zero] at hi
  exact ⟨Multiplicative.toAdd.injective hi.symm, (matched_zero ..).mp hm⟩

lemma orbit_close_unram (hv : v.ramIdx ℚ = 1)
    (ho : Orbit v x y) (h : |y.1.toAdd - x.1.toAdd| < logPrime v.p) : x = y := by
  obtain ⟨he, hm⟩ := ho.close h
  have hm' := (matched_unram hv).mp ((matched_zero ..).mpr hm)
  exact Prod.ext he (by simpa using hm'.symm)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
