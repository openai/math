module

public import OAI.NumberTheory.Langlands.Ainf.Gauss
import OAI.NumberTheory.Langlands.Witt.Bounded.Gauss

/-!
# Gauss norms on Ainf — basic API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ainf

open ArithmeticGeometry.Langlands Langlands

variable {p : ℕ} [Fact p.Prime]
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A]

open Langlands.Witt

lemma bounded_digit (x : Ainf p A) (i : ℕ) : (bounded x).digit i = (x.digit i).val := by
  simp [bounded]

lemma bounded_digit_neg (x : Ainf p A) {i : ℤ} (hi : i < 0) :
    (bounded x).digit i = 0 := by
  simp [bounded, Laurent.digit_of_neg _ hi]

lemma bounded_teichmuller (x : unitBall (Tilt p A)) :
    bounded (WittVector.teichmuller p x) = Bounded.teich p x.val :=
  Bounded.of_teich x

variable {s t d e : ℝ} {x y : Ainf p A}

section Gauss

variable (hs : 0 < s)
include hs

lemma gauss_nonneg (x : Ainf p A) : 0 ≤ gauss s x := Bounded.gauss_nonneg hs _

lemma gauss_zero : gauss s (0 : Ainf p A) = 0 := by
  rw [gauss, map_zero, Bounded.gauss_zero hs]

lemma gauss_one : gauss s (1 : Ainf p A) = 1 := by
  rw [gauss, map_one, Bounded.gauss_one hs]

lemma gauss_neg (x : Ainf p A) : gauss s (-x) = gauss s x := by
  simp only [gauss, map_neg, Bounded.gauss_neg hs]

lemma gauss_add (x y : Ainf p A) : gauss s (x + y) ≤ max (gauss s x) (gauss s y) := by
  rw [gauss, map_add]
  exact Bounded.gauss_add hs _ _

lemma gauss_mul_le (x y : Ainf p A) : gauss s (x * y) ≤ gauss s x * gauss s y := by
  rw [gauss, map_mul]
  exact Bounded.gauss_mul_le hs _ _

lemma gauss_mul [NormMulClass A] (x y : Ainf p A) :
    gauss s (x * y) = gauss s x * gauss s y := by
  rw [gauss, map_mul]
  exact Bounded.gauss_mul_of_digit_mul hs _ _ fun i j => by
    simp only [← Tilt.norm_sharp, map_mul, norm_mul]

lemma gauss_pow (x : Ainf p A) (n : ℕ) : gauss s (x ^ n) = gauss s x ^ n := by
  rw [gauss, map_pow]
  exact Bounded.gauss_pow hs _ _

lemma gauss_teichmuller (x : unitBall (Tilt p A)) :
    gauss s (WittVector.teichmuller p x) = ‖x.val‖ ^ s := by
  rw [gauss, bounded_teichmuller, Bounded.gauss_teich hs]

lemma gauss_p : gauss s (p : Ainf p A) = pRad p 1 := by
  rw [gauss, map_natCast]
  simpa [Algebra.smul_def, pRad, Real.rpow_neg (Nat.cast_nonneg p), Bounded.gauss_one hs] using
    (Bounded.gauss_smul hs (p : ℚ_[p]) (1 : Bounded p (Tilt p A)))

lemma gauss_antitone (hst : s ≤ t) (x : Ainf p A) : gauss t x ≤ gauss s x :=
  Bounded.gauss_antitone hs hst _ fun i => by
    rw [bounded, RingHom.comp_apply, Bounded.digit_of]
    exact (Laurent.digit (Laurent.of x) i).2

end Gauss


private lemma digit_threshold (hs : 0 < s) (i : ℕ) (d : ℝ) :
    pRad p d = (p : ℝ) ^ (-(i : ℤ)) * (pRad p ((d - i) / s)) ^ s := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  unfold pRad
  rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast, ← Real.rpow_mul hp.le,
    ← Real.rpow_add hp, neg_mul, div_mul_cancel₀ _ hs.ne']
  ring_nf

lemma high_iff_digit (hs : 0 < s) : High s x d ↔
    ∀ i : ℕ, Deep p (x.digit i).val ((d - i) / s) := by
  have hw (i : ℕ) : Bounded.weight s (bounded x) i ≤ pRad p d ↔
      Deep p (x.digit i).val ((d - i) / s) := by
    have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    rw [digit_threshold hs i, Bounded.weight, bounded_digit,
      mul_le_mul_iff_right₀ (zpow_pos hp _), Real.rpow_le_rpow_iff
      (norm_nonneg _) (pRad_nonneg ..) hs, Deep]
  constructor
  · intro h i
    exact (hw i).mp ((Bounded.weight_le_gauss hs _ _).trans h)
  · intro h
    apply Bounded.gauss_le
    intro i
    rcases lt_or_ge i 0 with hi | hi
    · simp [Bounded.weight, bounded_digit_neg x hi, hs.ne', pRad_nonneg]
    · rw [← Int.toNat_of_nonneg hi, hw]
      exact h _

lemma low_iff_digit (hs : 0 < s) : Low s x d ↔
    ∃ i : ℕ, Shallow p (x.digit i).val ((d - i) / s) := by
  have hw (i : ℕ) : pRad p d ≤ Bounded.weight s (bounded x) i ↔
      Shallow p (x.digit i).val ((d - i) / s) := by
    have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    rw [digit_threshold hs i, Bounded.weight, bounded_digit,
      mul_le_mul_iff_right₀ (zpow_pos hp _), Real.rpow_le_rpow_iff
      (pRad_nonneg ..) (norm_nonneg _) hs, Shallow]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Bounded.exists_weight_eq_gauss hs (bounded x)
    have hw' : pRad p d ≤ Bounded.weight s (bounded x) i := hi.ge.trans' h
    rcases lt_or_ge i 0 with hi' | hi'
    · simp [Bounded.weight, bounded_digit_neg x hi', hs.ne', not_le.mpr (pRad_pos p d)] at hw'
    · rw [← Int.toNat_of_nonneg hi', hw] at hw'
      exact ⟨_, hw'⟩
  · rintro ⟨i, hi⟩
    exact ((hw i).mpr hi).trans (Bounded.weight_le_gauss hs _ _)

lemma High.gauss_le (hx : High s x d) : gauss s x ≤ pRad p d := hx

lemma Low.le_gauss (hx : Low s x d) : pRad p d ≤ gauss s x := hx

lemma High.mono (hx : High s x d) (hed : e ≤ d) : High s x e :=
  hx.gauss_le.trans (pRad_le_pRad.mpr hed)

lemma Low.mono (hx : Low s x d) (hde : d ≤ e) : Low s x e :=
  (pRad_le_pRad.mpr hde).trans hx

lemma High.up (hx : High s x d) (hs : 0 < s) (hst : s ≤ t) : High t x d :=
  (gauss_antitone hs hst x).trans hx

lemma Low.down (hx : Low t x d) (hs : 0 < s) (hst : s ≤ t) : Low s x d :=
  hx.le_gauss.trans (gauss_antitone hs hst x)

lemma High.le (hx : High s x d) (hx' : Low s x e) : d ≤ e :=
  pRad_le_pRad.mp (hx'.le_gauss.trans hx)

lemma high_zero (hs : 0 < s) : High s (0 : Ainf p A) d := by
  simp [High, gauss_zero hs, pRad_nonneg]

lemma high_base (hs : 0 < s) (x : Ainf p A) : High s x 0 := by
  rw [high_iff_digit hs]
  intro i
  apply (deep_zero_iff.mpr (x.digit i).2).mono
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_nonneg i)) hs.le

lemma High.neg (hx : High s x d) (hs : 0 < s) : High s (-x) d := by
  rw [High, gauss_neg hs]
  exact hx

lemma High.add (hx : High s x d) (hy : High s y d) (hs : 0 < s) :
    High s (x + y) d :=
  (gauss_add hs x y).trans (max_le hx hy)

lemma High.sub (hx : High s x d) (hy : High s y d) (hs : 0 < s) :
    High s (x - y) d := by
  rw [sub_eq_add_neg]
  exact hx.add (hy.neg hs) hs

lemma High.mul (hx : High s x d) (hy : High s y e) (hs : 0 < s) :
    High s (x * y) (d + e) := by
  rw [High, pRad_add]
  exact (gauss_mul_le hs x y).trans (mul_le_mul hx hy (gauss_nonneg hs _) (pRad_nonneg ..))

lemma Low.mul [NormMulClass A] (hx : Low s x d) (hy : Low s y e) (hs : 0 < s) :
    Low s (x * y) (d + e) := by
  rw [Low, pRad_add, gauss_mul hs]
  exact mul_le_mul hx hy (pRad_nonneg ..) (gauss_nonneg hs _)

/-- Paying one unit of depth at radius `s`, we can increase to
radius `c * s` at cost `c`, because the p-index is nonnegative. -/
lemma Low.scale {c : ℝ} (hx : Low s x d) (hs : 0 < s) (hc : 1 ≤ c) :
    Low (c * s) x (c * d) := by
  have ht := mul_pos (zero_lt_one.trans_le hc) hs
  obtain ⟨i, hi⟩ := (low_iff_digit hs).mp hx
  refine (low_iff_digit ht).mpr ⟨i, hi.mono ?_⟩
  rw [le_div_iff₀ ht, mul_left_comm, div_mul_cancel₀ _ hs.ne', mul_sub]
  exact sub_le_sub_left (le_mul_of_one_le_left (Nat.cast_nonneg i) hc) _

end OAI.NumberTheory.Langlands.Ainf
