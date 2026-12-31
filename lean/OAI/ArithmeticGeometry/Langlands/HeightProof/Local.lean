module

public import OAI.ArithmeticGeometry.Langlands.HeightProof.Denominator
public import OAI.NumberTheory.Langlands.PlaceAbsoluteValues
import OAI.NumberTheory.Langlands.Place.Prolongation

/-!
# Single-place estimates
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.HeightProof

open NumberTheory.Langlands

open _root_.NumberField Real Finset Height Module

variable {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
variable {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F]
variable {ι : Type} [Finite ι]

private lemma nat_bound (v : FinPlace E) (n : ℕ) (hn : n ≠ 0) :
    1 ≤ n * v.toPlace.abv n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hd : v.p.val ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have hm := right_ne_zero_of_mul hn
      have hp : (v.p.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr v.p.property.ne_zero
      rw [Nat.cast_mul, Nat.cast_mul, map_mul, v.abv_p, mul_mul_mul_comm,
        mul_inv_cancel₀ hp, one_mul]
      exact ih m (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm) v.p.property.one_lt) hm
    · refine one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)) ?_
      have h := le_of_not_gt ((v.abv_int_lt_one_iff _).not.mpr ((v.natCast_mem n).not.mpr hd))
      simpa using h

private lemma upper (v : Place E) (x : E) :
    log (v.abv x) ≤ finrank ℚ E * weilHeight x := by
  by_cases hx : x = 0
  · simp [hx, weilHeight_zero]
  rw [log_le_iff_le_exp (v.abv.pos_iff.mpr hx)]
  cases v with
  | finite v =>
    obtain ⟨n, hn, hle, hi⟩ := exists_nat_le_mulHeight₁ x
    have h : v.toPlace.abv n * v.toPlace.abv x ≤ 1 := by
      rw [← map_mul]
      exact v.abv_int_le_one ⟨_, hi⟩
    rw [degree_mul, logHeight₁_eq_log_mulHeight₁, exp_log (mulHeight₁_pos _)]
    refine le_trans ?_ hle
    exact (mul_le_mul_iff_right₀
      (v.toPlace.abv.pos_iff.mpr (Nat.cast_ne_zero.mpr hn))).mp
      (h.trans ((nat_bound v n hn).trans_eq (mul_comm ..)))
  | infinite v =>
    change v x ≤ _
    rw [← v.norm_embedding_eq]
    exact (norm_embedding_le_house x v.embedding).trans (house_le_weilHeight x)

lemma place_le_weilHeight (v : Place E) (x : E) :
    |log (v.abv x)| ≤ finrank ℚ E * weilHeight x := by
  have h := upper v x⁻¹
  rw [map_inv₀, log_inv, weilHeight_inv] at h
  exact abs_le.mpr ⟨by simpa using neg_le_neg h, upper v x⟩

lemma log_abv_le_weilHeight (a : AbsoluteValue K ℝ)
    (v : Place ℚ) (ha : ∀ q : ℚ, a q = v.abv q) {x : K} (hx : IsAlgebraic ℚ x) :
    |log (a x)| ≤ (minpoly ℚ x).natDegree * weilHeight x := by
  obtain ⟨E, _, _, f, y, rfl, hd⟩ := simple_field hx
  have h (q : ℚ) : a (f (algebraMap ℚ E q)) = v.abv q := by simpa using ha q
  obtain ⟨w, hw, -⟩ := v.exists_of_abv (algebraMap ℚ E) (a.comp f.injective) h
  rw [← hd, weilHeight_map, show a (f y) = w.abv y by rw [hw]; rfl]
  exact place_le_weilHeight w y

end OAI.ArithmeticGeometry.Langlands.HeightProof
