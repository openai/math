module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitImpl.Rect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitRing.BasicAlgebra

/-!
# Digit depth
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Filter
open scoped ENNReal

namespace DigitImpl

open ArithmeticGeometry.Langlands Langlands

attribute [local instance 1] digitQp

variable {p : ℕ} [Fact p.Prime] {A : Type 1} [NormedCommRing A]
  [NormedAlgebra (Cp p) A] [NormPowClass A] [NormOneClass A]
  [CompleteSpace A] [IsUltrametricDist A]
local notation "F" => unitBall (Tilt p A)
local notation "K" => Tilt p (Cp p)
local notation "W" => Ainf p A
local notation "C" => AinfC p
local notation "L" => Real.log p
local notation "ι" => algebraMap C W

def dep (k : ℕ) (x : W) : ℝ≥0∞ :=
  ⨆ (b : ℝ) (_ : Bound k x b), ENNReal.ofReal b

lemma dep_iff {k : ℕ} {x : W} {b : ℝ} :
    ENNReal.ofReal b ≤ dep k x ↔ Bound k x b := by
  refine ⟨fun h i hi => grade_of_lt fun s hs => ?_, fun h => le_iSup₂_of_le b h le_rfl⟩
  rcases le_or_gt s 0 with hs' | hs'
  · exact ((bound_zero k x).mono hs') i hi
  · obtain ⟨c,hc⟩ := lt_iSup_iff.mp <|
      ((ENNReal.ofReal_lt_ofReal_iff (hs'.trans hs)).mpr hs).trans_le h
    obtain ⟨hc,hsc⟩ := lt_iSup_iff.mp hc
    exact (hc i hi).mono <| le_of_not_ge (fun e => hsc.not_ge (ENNReal.ofReal_le_ofReal e))

private lemma depth_eq (p : ℕ) [Fact p.Prime] {a b : ℝ≥0∞}
    (h : ∀ c, ENNReal.ofReal c ≤ a ↔ ENNReal.ofReal c ≤ b) : a = b :=
  le_antisymm
    (DigitRing.depth_order p (fun _ hr => (h _).mp hr.le))
    (DigitRing.depth_order p (fun _ hr => (h _).mpr hr.le))

lemma dep_add (k : ℕ) (x y : W) : min (dep k x) (dep k y) ≤ dep k (x+y) := by
  refine DigitRing.depth_order p fun r hr => ?_
  have h := hr.le
  rw [le_min_iff, dep_iff, dep_iff, bound_rect, bound_rect] at h
  rw [dep_iff, bound_rect]
  exact Ideal.add_mem _ h.1 h.2

lemma dep_mono (k : ℕ) (x y : W) : dep k x ≤ dep k (x*y) := by
  refine DigitRing.depth_order p fun r hr => ?_
  have h := hr.le
  rw [dep_iff, bound_rect] at h ⊢
  exact Ideal.mul_mem_right _ _ h

lemma dep_congr {k : ℕ} {x y : W} (h : (p : W)^k ∣ x-y) : dep k x = dep k y :=
  depth_eq p (fun _ => dep_iff.trans <| (bound_congr h _).trans dep_iff.symm)

lemma dep_smul (k : ℕ) (r : ℚ) (x : W) :
    dep k (boxBracket p r • x) = ENNReal.ofReal (r*L) + dep k x := by
  rcases le_total r 0 with hr|hr
  · rw [boxBracket_nonpos p hr, one_smul, ENNReal.ofReal_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hr) (lp p).le), zero_add]
  refine depth_eq p fun b => ?_
  have hn : 0 ≤ r*L := mul_nonneg (by exact_mod_cast hr) (lp p).le
  rw [← tsub_le_iff_left, ← ENNReal.ofReal_sub b hn, dep_iff, dep_iff,
    ← bound_smul hr x, add_sub_cancel]

lemma dep_mul (k : ℕ) (x y : W) : dep k x + dep k y ≤ dep k (x*y) := by
  by_cases ht : dep k (x*y) = ∞
  · rw [ht]; exact le_top
  have hy : dep k y ≤ dep k (x*y) := mul_comm y x ▸ dep_mono k y x
  suffices dep k x ≤ dep k (x*y) - dep k y by
    exact (add_le_add_left this _).trans_eq (tsub_add_cancel_of_le hy)
  refine DigitRing.depth_order p fun r hr =>
    ENNReal.le_sub_of_add_le_right ((hy.trans_lt (lt_top_iff_ne_top.mpr ht)).ne) ?_
  have h := hr.le
  rw [dep_iff, bound_rect, boxRect, boxPair, Ideal.map_span,
    Set.image_insert_eq, Set.image_singleton, map_pow, map_natCast, Ideal.mem_span_pair] at h
  obtain ⟨a,b,h⟩ := h
  rw [dep_congr (x := x*y) (y := boxBracket p r • (y*b)) (by rw [← h, Algebra.smul_def]; exact ⟨a*y, by ring⟩),
    dep_smul]
  exact add_le_add le_rfl (dep_mono k y b)

lemma dep_anti {k l : ℕ} (h : k ≤ l) (x : W) : dep l x ≤ dep k x :=
  DigitRing.depth_order p fun _ hr =>
    dep_iff.mpr fun i hi => dep_iff.mp hr.le i (hi.trans_le h)

lemma dep_top (k : ℕ) (x : W) : dep k x = ∞ ↔ (p : W)^k ∣ x := by
  rw [← sub_zero x, dvd_step, sub_zero]
  constructor
  · intro h i hi
    rw [WittVector.zero_digit]
    exact eq_zero_of_grade (fun _ => dep_iff.mp (by rw [h]; exact le_top) i hi)
  · intro h
    refine top_unique (DigitRing.depth_order p fun _ _ => dep_iff.mpr fun i hi => ?_)
    rw [h i hi, WittVector.zero_digit]
    exact grade_zero

lemma dep_p (k : ℕ) (x : W) : dep (k+1) ((p : W)*x) = dep k x := by
  refine depth_eq p fun b => ?_
  rw [mul_comm, ← pow_one (p : W), dep_iff, dep_iff]
  constructor
  · intro h i hi
    rw [← WittVector.digit_mul_pow_add x i 1]
    exact h _ (Nat.succ_lt_succ hi)
  · rintro h (_|i) hi
    · rw [WittVector.digit_mul_pow_of_lt _ Nat.zero_lt_one]; exact grade_zero
    · rw [WittVector.digit_mul_pow_add]; exact h _ (Nat.lt_of_succ_lt_succ hi)

lemma bound_phi_zpow (k : ℕ) (x : W) (i : ℤ) (b : ℝ) :
    Bound k ((Witt.frob ^ i) x) ((p : ℝ)^i*b) ↔ Bound k x b := by
  have aux (n : ℕ) (x : W) (b : ℝ) :
      Bound k ((Witt.frob ^ n) x) ((p : ℝ)^n*b) ↔ Bound k x b := by
    induction n with
    | zero => rw [pow_zero, pow_zero, one_mul]; rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_assoc]
      exact (bound_phi ((Witt.frob ^ n) x) k _).trans ih
  cases i with
  | ofNat n => exact aux n x b
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, ← aux (n+1),
      mul_inv_cancel_left₀ (pow_ne_zero _ (pp p).ne')]
    change Bound k ((Witt.frob ^ (n+1)) ((Witt.frob ^ (n+1)).symm x)) b ↔ _
    rw [RingEquiv.apply_symm_apply]

lemma dep_phi (k : ℕ) (i : ℤ) (x : W) :
    dep k ((Witt.frob ^ i) x) = ENNReal.ofReal ((p : ℝ)^i) * dep k x := by
  refine depth_eq p fun b => ?_
  have hp := zpow_pos (pp p) i
  rw [← mul_inv_cancel_left₀ hp.ne' b, dep_iff, bound_phi_zpow,
    ENNReal.ofReal_mul hp.le,
    ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    dep_iff]

/-- The set defining J already is an ideal. -/
lemma mem_residue (x : W) :
    x ∈ Ideal.span {x : W | ∀ k, 0 < dep k x} ↔ ∀ k, 0 < dep k x := by
  refine ⟨fun h => ?_, fun h => Ideal.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    intro k
    rw [(dep_top k _).mpr (dvd_zero _)]
    simp
  | add x y _ _ hx hy => exact fun k => (lt_min (hx k) (hy k)).trans_le (dep_add k x y)
  | smul a x _ hx =>
    rw [smul_eq_mul, mul_comm]
    exact fun k => (hx k).trans_le (dep_mono k x a)

/-- Positive depth witnessed by truncation. -/
lemma near_residue (k : ℕ) (x : W) :
    (∃ y : W, ∀ l, 0 < dep l (x - (p : W)^k * y)) ↔ 0 < dep k x := by
  constructor
  · rintro ⟨y,h⟩
    exact (h k).trans_eq <| dep_congr (by rw [sub_right_comm, sub_self, zero_sub]; simp)
  · intro hx
    obtain ⟨b,-,hb,hb'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hx
    obtain ⟨z,hz⟩ := WittVector.exists_digit (p := p) (fun i => if i < k then x.digit i else 0)
    obtain ⟨y,hy⟩ := (dvd_step k x z).mpr (fun i hi => by rw [hz, ite_eq_left hi])
    refine ⟨y, fun l => hb.trans_le (dep_iff.mpr fun i _ => ?_)⟩
    rw [← hy, sub_sub_cancel, hz]
    split
    · exact dep_iff.mp hb'.le i ‹_›
    · exact grade_zero

end DigitImpl
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
