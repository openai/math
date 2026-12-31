module

public import OAI.ArithmeticGeometry.Langlands.Marker.Tag.TagPower
public import OAI.NumberTheory.Langlands.BlochKato.CopiesFin

/-!
# Power tag compared to copies
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.Marker.Tag

open NumberTheory.Langlands

open BlochKato EN Lab

variable {ι R : Type} [Finite ι] [AddCommGroup R] [Finite R]
  (u : Tag ι R) {a : ℝ}

lemma tone_le (ha : 0 ≤ a) (x y : ι → R) (c : ℝ) :
    (x ≠ y → u.tone a x y ≤ c) ↔
     (c < a → x - y ∈ u.T) ∧ (c < 0 → x - y ∈ u.S) ∧ (c < -a → x = y) := by
  by_cases h : x = y
  · simp [h]
  rw [imp_iff_right h, tone, ite_eq_right h]
  by_cases ht : x - y ∈ u.T
  · by_cases hs : x - y ∈ u.S
    · simp [ht, hs, h]
    · simp [ht, hs, h]; grind
  · simp [ht, h]; grind

lemma tone_power_le (ha : 0 ≤ a) (M : ℕ) (x y : Fin M → ι → R) (c : ℝ) :
    (x ≠ y → (u.power M).tone a x y ≤ c) ↔
    ∀ i, x i ≠ y i → u.tone a (x i) (y i) ≤ c := by
  simp_rw [tone_le _ ha, power, AddSubgroup.mem_pi, Set.mem_univ, forall_true_left,
    Pi.sub_apply, funext_iff]
  grind


lemma tone_copies (ha : 0 ≤ a) (n : ℕ) :
    (u.tone a).copies n = Tone.pull (repFlatten _ n) ((u.power (2^n)).tone a) := by
  funext x y
  rw [Tone.pull]
  by_cases h : x = y
  · rw [h, ((u.good_tone ha).copies n).self y, (good_tone _ ha).self]
  · apply eq_of_forall_ge_iff
    intro c
    refine (imp_iff_right h).symm.trans ?_
    rw [Tone.copies_le, ← tone_power_le _ ha]
    exact imp_iff_right ((repFlatten _ n).injective.ne h)

lemma tone_pilot (d : PosReal) (n : ℕ) :
    repScale d n • (u.tone (√2)⁻¹).copies n =
      Tone.pull (repFlatten _ n) (u.pilot (2^n) d) := by
  have e : repScale d n * (√2)⁻¹ = d.val / √(2 * ((2^n : ℕ) : ℝ)) := by
    have he : √((2 : ℝ)^n) = (√2)^n := by
      rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _),
        Real.sq_sqrt (by positivity), pow_right_comm, Real.sq_sqrt (by positivity)]
    rw [repScale, Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_mul (by norm_num), he]
    rw [div_eq_mul_inv, mul_inv, inv_pow]
    ring
  rw [← Tone.copies_smul _ (repScale_pos d n).le, smul_tone, e]
  exact tone_copies _ (div_nonneg d.property.le (Real.sqrt_nonneg _)) _

end OAI.ArithmeticGeometry.Langlands.Marker.Tag
