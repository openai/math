module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Step.Delta

/-!
# Difference operator on one mode

Going from stage n+b to n+b+1, consider the subspace generated over
stage n+b by a single nonconstant power of Y (exponent 1 to p−1).
We show the difference operator restricted to it is invertible with
norm control.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open NumberTheory.Langlands

open FF FF.B

private lemma near_bijective {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    [CompleteSpace E] (D : E →+ E) {r : ℝ} (h0 : 0 < r) (hr : r < 1)
    (h : ∀ x, ‖D x - x‖ ≤ r * ‖x‖) :
    (∀ x, ‖D x‖ = ‖x‖) ∧ Function.Surjective D := by
  have norm (x) : ‖D x‖ = ‖x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    rw [← norm_neg x]
    apply IsUltrametricDist.norm_eq_of_add_norm_lt_max
    rw [norm_neg, ← sub_eq_add_neg]
    exact ((h x).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hx) hr)).trans_le
      (le_max_right ..)
  refine ⟨norm, fun x ↦ ?_⟩
  have iso : Isometry D := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, ← map_sub, norm, dist_eq_norm]
  change x ∈ Set.range D
  refine closed_improve iso.isClosedEmbedding.isClosed_range (Set.range_nonempty D)
    h0 hr ?_
  rintro _ ⟨y, rfl⟩ _
  refine ⟨_, ⟨y + (x - D y), rfl⟩, ?_⟩
  rw [dist_eq_norm, dist_eq_norm, map_add, ← sub_sub, norm_sub_rev]
  exact h _

variable [Theory] [Estimates] {p : ℕ} [hp : Fact p.Prime] {I : Region} [Good I]
  {g : Gp p} {n b : ℕ}

lemma High.pow_factor (h : High p I n) {j : ℕ} (hj : 0 < j) (hj' : j < p) :
    let z := Y p I n ^ j - 1
    IsUnit z ∧ Ring.inverse z ∈ stage p I n ∧
      ∀ s ∈ I, gauss s z = q p n s := by
  let a : ℚ_[p] := j
  have ha : ‖a‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr
      (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj hj'))
  let t := T p I n
  let y := Y p I n
  let w := a • t
  have hw {s} (hs : s ∈ I) : gauss s w = q p n s := by
    unfold w t; rw [gauss_smul, ha, one_mul, h.gauss_T hs]
  have hi : w * (a⁻¹ • Ring.inverse t) = 1 := by
    unfold w
    rw [smul_mul_smul_comm, mul_inv_cancel₀ (by unfold a; exact_mod_cast (show j ≠ 0 from hj.ne')),
      one_smul, Ring.mul_inverse_cancel _ h.unit]
  let z := y ^ j - 1
  have he (s) (hs : s ∈ I) : gauss s (z - w) < gauss s w := by
    let f (k : ℕ) := ∑ i ∈ Finset.range k, y ^ i
    have hf (k) : f k * t = y ^ k - 1 := geom_sum_mul ..
    have hb (k) : gauss s (f k) ≤ 1 :=
      gauss_sum_le zero_le_one fun i _ ↦ by
        unfold y; rw [gauss_pow, gauss_Y _ _ hs, one_pow]
    have hsmall : gauss s (f j - (j : A p I)) ≤ q p n s := by
      rw [show (j : A p I) = ∑ _ ∈ Finset.range j, (1 : A p I) by simp]
      unfold f
      rw [← Finset.sum_sub_distrib]
      refine gauss_sum_le (q_pos ..).le fun k _ ↦ ?_
      rw [← hf, gauss_mul, show t = T p I n from rfl, h.gauss_T hs]
      exact mul_le_of_le_one_left (q_pos ..).le (hb k)
    have e : z - w = (f j - (j : A p I)) * t := by
      unfold z w a
      rw [Algebra.smul_def, map_natCast, sub_mul, hf]
    rw [hw hs, e, gauss_mul]
    unfold t
    rw [h.gauss_T hs]
    exact mul_lt_of_lt_one_left (q_pos ..) (hsmall.trans_lt (q_lt p _ (I.pos hs)))
  let R := stage p I n
  obtain ⟨hu, hm⟩ := inverse_near_mem R (stage_closed ..)
    (R.sub_mem (R.pow_mem (Y_mem _ _ _) j) R.one_mem)
    (IsUnit.of_mul_eq_one _ hi)
    (by rw [inverse_eq _ hi]; exact R.smul_mem (Ti_mem _ _ _) _) he
  exact ⟨hu, hm, fun s hs ↦ (show gauss s z = gauss s w by
    apply gauss_eq_of_sub_lt; exact he s hs).trans (hw hs)⟩

/-- Single-mode difference operator, after factoring off Y^j. -/
def mode (g : Gp p) (I : Region) [Good I] (n j : ℕ) : A p I →+ A p I where
  toFun x := Y p I (n+1) ^ j * g • x - x
  map_zero' := by simp
  map_add' := by intros; rw [smul_add, mul_add, add_sub_add_comm]

namespace Step

variable (hg : Step g b) (h : High p I n)

include hg in
omit [Estimates] in
lemma diff_mode (j : ℕ) (x : A p I) :
    diff g (Y p I (n+b+1) ^ j * x) =
      Y p I (n+b+1) ^ j * mode g I n j x := by
  rw [diff_apply, smul_mul', smul_pow', add_right_comm n b, hg.smul_Y,
    mul_pow, mul_assoc, ← mul_sub]
  rfl

include hg h

lemma mode_mem (j) {x} (hx : x ∈ stage p I (n+b)) :
    mode g I n j x ∈ stage p I (n+b) :=
  (stage ..).sub_mem ((stage ..).mul_mem
    ((stage ..).pow_mem
      (h.succ.stage_mono (by have := hg.large; omega) (Y_mem _ _ _)) _)
    (hg.stable h hx)) hx

lemma mode_result {u : ℝ} (hu : ∀ s ∈ I, s ≤ u) {j : ℕ} (hj : 0 < j) (hj' : j < p) :
    (∀ x ∈ stage p I (n+b), ‖x‖ ≤ (q p (n+1) u)⁻¹ * ‖mode g I n j x‖) ∧
    (∀ y ∈ stage p I (n+b), ∃ x ∈ stage p I (n+b), mode g I n j x = y) := by
  let R := stage p I (n+b)
  let y := Y p I (n+1) ^ j
  let z := y - 1
  let a := Ring.inverse z
  obtain ⟨hz, ha, hv⟩ := h.succ.pow_factor hj hj'
  change IsUnit z at hz
  have ham : a ∈ R := h.succ.stage_mono (by have := hg.large; omega) ha
  have az : z*a = 1 := Ring.mul_inverse_cancel _ hz
  have an : ‖a‖ ≤ (q p (n+1) u)⁻¹ := by
    refine (norm_le_iff ..).mpr fun s hs ↦ ?_
    rw [← one_div, le_div_iff₀' (q_pos ..)]
    refine (mul_le_mul_of_nonneg_right ((q_anti p _).antitone (hu s hs))
      (gauss_nonneg ..)).trans ?_
    have gv : gauss s z = q p (n+1) s := hv _ hs
    rw [← gv, ← gauss_mul, az, gauss_one]
  let D : R →+ R := {
    toFun x := ⟨a * mode g I n j x.val, R.mul_mem ham (hg.mode_mem h j x.property)⟩
    map_zero' := Subtype.ext (by simp)
    map_add' := fun _ _ ↦ Subtype.ext (by simp [mul_add]) }
  obtain ⟨l, hl, r, -, bd⟩ := bounds I
  have near (x : R) : ‖D x - x‖ ≤ q p (n+b) l * ‖x‖ := by
    change ‖(D x).val - x.val‖ ≤ _
    refine (norm_le_iff ..).mpr fun s hs ↦ ?_
    have e : z * ((D x).val - x.val) = y * diff g x.val := by
      change z * (a * (y * g • x.val - x.val) - x.val) = _
      rw [mul_sub, ← mul_assoc, az, one_mul, diff_apply]
      unfold z
      ring
    have gv : gauss s z = q p (n+1) s := hv _ hs
    have gy : gauss s y = 1 := by unfold y; rw [gauss_pow, gauss_Y _ _ hs, one_pow]
    apply (mul_le_mul_iff_right₀ (q_pos p (n+1) s)).mp
    rw [← gv, ← gauss_mul, e, gauss_mul, gy, one_mul, gv, ← mul_assoc]
    refine (hg.gain h hs x.property).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((q_anti p _).antitone (bd s hs).1)
      (q_pos ..).le) (gauss_le_norm x.val hs) (gauss_nonneg ..)
        (mul_nonneg (q_pos ..).le (q_pos ..).le)
  have : CompleteSpace R := inferInstanceAs (CompleteSpace (stage p I (n+b)))
  obtain ⟨norm, sur⟩ := near_bijective D (q_pos ..) (q_lt p _ (I.pos hl)) near
  constructor
  · intro x hx
    change ‖(⟨x,hx⟩ : R)‖ ≤ _
    rw [← norm]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right an (norm_nonneg _))
  · intro v hv
    obtain ⟨x, hx⟩ := sur ⟨_, R.mul_mem ham hv⟩
    have haunit : IsUnit a := IsUnit.of_mul_eq_one _ ((mul_comm ..).trans az)
    exact ⟨x, x.property, haunit.mul_right_inj.mp (congrArg Subtype.val hx)⟩

end Step

end OAI.ArithmeticGeometry.Langlands.Sen.CC
