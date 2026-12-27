module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierDefs
import OAI.NumberTheory.BirchSwinnertonDyer.Test
import Mathlib.MeasureTheory.Group.Integral


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open Common Set MeasureTheory

variable {G : Type} [Group G] [Finite G]

/-! ## Left and right -/

/-- Right shift for central laws. -/
lemma corr_eq_right {L : Law G} (hL : L.IsCentral) (f h : G → ℝ → ℝ) (w : ℝ) :
    corr L f h w = L.expect (fun a ↦
      (Law.uniform G).expect fun g ↦ ∫ x, f g x * h (g * a) (x + w)) := by
  let := Fintype.ofFinite G
  simp only [corr, Law.expect_eq, Finset.smul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Equiv.sum_comp ((Equiv.mulLeft g).trans (Equiv.mulRight g⁻¹))]
  simp [hL _]

/-- Off the difference of the supports. -/
lemma corr_eq_zero (L : Law G) {f h : G → ℝ → ℝ} {w : ℝ}
    (he : ∀ g g' x, f g x ≠ 0 → h g' (x + w) = 0) :
    corr L f h w = 0 := by
  have hz (g g' x) : f g x * h g' (x + w) = 0 :=
    mul_eq_zero.mpr (or_iff_not_imp_left.mpr (he g g' x))
  simp [corr, hz]

lemma corr_swap (L : Law G) (f h : G → ℝ → ℝ) (w : ℝ) :
    corr L f h w = corr (L.map (·⁻¹)) h f (-w) := by
  unfold corr
  rw [Law.expect_map]
  refine congrArg L.expect (funext fun a ↦ ?_)
  let := Fintype.ofFinite G
  simp only [Law.expect_uniform]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft a)]
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  conv_rhs => rw [← integral_add_right_eq_self _ w]
  simp [mul_comm]

lemma corr_point_one (f : G → ℝ → ℝ) :
    corr (Law.point 1) f f 0 = l2Sq f := by
  let := Fintype.ofFinite G
  simp only [corr_def, Law.expect_point, one_mul, add_zero, l2Sq_def_real, sq]

lemma corr_nonneg (L : Law G) {f h : G → ℝ → ℝ} (hf : 0 ≤ f) (hh : 0 ≤ h) (w : ℝ) :
    0 ≤ corr L f h w :=
  L.expect_nonneg fun _ ↦ (Law.uniform G).expect_nonneg fun _ ↦
    integral_nonneg fun _ ↦ mul_nonneg (hf _ _) (hh _ _)

/-! ## Bilinearity -/

section

variable (L : Law G)

@[simp] lemma corr_zero_left (f : G → ℝ → ℝ) (w : ℝ) : corr L 0 f w = 0 := by
  simp [corr]

@[simp] lemma corr_zero_right (f : G → ℝ → ℝ) (w : ℝ) : corr L f 0 w = 0 := by
  simp [corr]

lemma corr_smul_left (c : ℝ) (f h : G → ℝ → ℝ) (w : ℝ) :
    corr L (c • f) h w = c * corr L f h w := by
  let := Fintype.ofFinite G
  simp only [corr, Pi.smul_apply, Law.expect_eq, smul_eq_mul, mul_assoc, integral_const_mul,
    mul_left_comm _ c, ← Finset.mul_sum]

lemma corr_smul_right (c : ℝ) (f h : G → ℝ → ℝ) (w : ℝ) :
    corr L f (c • h) w = c * corr L f h w := by
  rw [corr_swap, corr_swap L f h, corr_smul_left]

end

namespace BVTest

variable {f h k : G → ℝ → ℝ}

omit [Group G] [Finite G] in
lemma integrable_mul_shift (hf : BVTest f) (hh : BVTest h) (g g' : G) (w : ℝ) :
    Integrable (fun x ↦ f g x * h g' (x + w)) :=
  (hf.mul ((hh.comp_add w).reindex fun _ ↦ g')).integrable g

lemma corr_add_left (hf : BVTest f) (hh : BVTest h) (hk : BVTest k)
    (L : Law G) (w : ℝ) :
    corr L (f + h) k w = corr L f k w + corr L h k w := by
  simp only [corr, Pi.add_apply, add_mul,
    integral_add (hf.integrable_mul_shift hk _ _ _) (hh.integrable_mul_shift hk _ _ _),
    Law.expect_add]

lemma corr_add_right (hf : BVTest f) (hh : BVTest h) (hk : BVTest k)
    (L : Law G) (w : ℝ) :
    corr L f (h + k) w = corr L f h w + corr L f k w := by
  rw [corr_swap, corr_swap L f h, corr_swap L f k, hh.corr_add_left hk hf]

lemma corr_sum_left {ι : Type*} {S : Finset ι} {f : ι → G → ℝ → ℝ}
    (hf : ∀ i ∈ S, BVTest (f i)) (hh : BVTest h) (L : Law G) (w : ℝ) :
    corr L (∑ i ∈ S, f i) h w = ∑ i ∈ S, corr L (f i) h w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hs : ∀ j ∈ S, BVTest (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      (hf _ (Finset.mem_insert_self ..)).corr_add_left (sum hs) hh, ih hs]

lemma corr_sum_right {ι : Type*} {S : Finset ι} {h : ι → G → ℝ → ℝ}
    (hf : BVTest f) (hh : ∀ i ∈ S, BVTest (h i)) (L : Law G) (w : ℝ) :
    corr L f (∑ i ∈ S, h i) w = ∑ i ∈ S, corr L f (h i) w := by
  rw [corr_swap, corr_sum_left hh hf]
  exact Finset.sum_congr rfl fun _ _ ↦ (corr_swap ..).symm

/-! ## Support and bounds -/

lemma corr_eq_zero_outside (hf : BVTest f) (hh : BVTest h) :
    ∃ R : ℝ, ∀ (L : Law G) (w : ℝ), R < |w| → corr L f h w = 0 := by
  obtain ⟨A, _, ha⟩ := hf.exists_support
  obtain ⟨B, _, hb⟩ := hh.exists_support
  refine ⟨A + B, fun L w hw ↦ corr_eq_zero L fun g g' x hx ↦ ?_⟩
  by_contra h'
  have h₁ := abs_le.mp (ha _ _ hx)
  have h₂ := abs_le.mp (hb _ _ h')
  rcases lt_abs.mp hw with _ | _ <;> linarith

lemma compact_corr (hf : BVTest f) (hh : BVTest h) (L : Law G) :
    HasCompactSupport (corr L f h) := by
  obtain ⟨R, hR⟩ := hf.corr_eq_zero_outside hh
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
  intro w hw
  exact abs_le.mp (le_of_not_gt fun he ↦ hw (hR L w he))

omit [Group G] in
private lemma abs_expect_le (L : Law G) {u v : G → ℝ} (h : ∀ g, |u g| ≤ v g) :
    |L.expect u| ≤ L.expect v := by
  let := Fintype.ofFinite G
  rw [Law.expect_eq, Law.expect_eq]
  refine le_trans (Finset.abs_sum_le_sum_abs ..) (Finset.sum_le_sum fun g _ ↦ ?_)
  rw [smul_eq_mul, abs_mul, abs_of_nonneg (L.nonneg g)]
  exact mul_le_mul_of_nonneg_left (h g) (L.nonneg g)

lemma abs_corr_le (hf : BVTest f) (hh : BVTest h) (L : Law G) (w : ℝ) :
    |corr L f h w| ≤ (l2Sq f + l2Sq h) / 2 := by
  let := Fintype.ofFinite G
  unfold corr
  rw [← L.expect_const ((l2Sq f + l2Sq h) / 2)]
  apply abs_expect_le
  intro a
  calc
    _ ≤ (Law.uniform G).expect (fun g ↦
        ((∫ x, ‖f g x‖ ^ 2) + ∫ x, ‖h (a * g) x‖ ^ 2) / 2) := by
      refine abs_expect_le _ fun g ↦ ?_
      have hi := (hh.integrable_norm_sq (a * g)).comp_add_right w
      rw [← integral_add_right_eq_self (fun x ↦ ‖h (a * g) x‖ ^ 2) w,
        ← integral_add (hf.integrable_norm_sq g) hi, ← integral_div, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le
        (((hf.integrable_norm_sq g).add hi).div_const _) ?_
      refine Filter.Eventually.of_forall fun x ↦ ?_
      change ‖f g x * h (a * g) (x + w)‖ ≤ (_ + _) / 2
      rw [norm_mul]
      nlinarith [sq_nonneg (‖f g x‖ - ‖h (a * g) (x + w)‖)]
    _ = _ := by
      rw [Law.expect_uniform, smul_eq_mul, ← Finset.sum_div, Finset.sum_add_distrib,
        l2Sq_def, l2Sq_def, ← Equiv.sum_comp (Equiv.mulLeft a)
          (fun g ↦ ∫ x, ‖h g x‖ ^ 2)]
      simp only [Equiv.coe_mulLeft]
      ring

lemma abs_corr_self_le (hf : BVTest f) (L : Law G) (w : ℝ) :
    |corr L f f w| ≤ l2Sq f := by
  linarith [hf.abs_corr_le hf L w]

/-! ## Continuity -/

lemma lipschitz_corr (hf : BVTest f) (hh : BVTest h) :
    ∃ C, ∀ (L : Law G), LipschitzWith C (corr L f h) := by
  obtain ⟨A, hA, ha⟩ := hf.exists_bound
  obtain ⟨B, hB, hb⟩ := hh.exists_variationBound
  refine ⟨⟨A * B, mul_nonneg hA hB⟩, fun L ↦ LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  let C := A * B * |u - v|
  have aux (L : Law G) {s t : G → ℝ} (he : ∀ g, |s g - t g| ≤ C) :
      |L.expect s - L.expect t| ≤ C := by
    have he' := abs_expect_le L (v := fun _ ↦ C) he
    rw [Law.expect_const] at he'
    simpa only [Law.expect, smul_sub, Finset.sum_sub_distrib] using he'
  rw [Real.dist_eq, Real.dist_eq]
  exact aux L fun a ↦ aux (Law.uniform G) fun g ↦ by
    rw [← integral_sub (hf.integrable_mul_shift hh g _ u)
      (hf.integrable_mul_shift hh g _ v), ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ x, A * dist (h (a * g) (x + u)) (h (a * g) (x + v)) := by
        have hi := hh.integrable (a * g)
        simp only [dist_eq_norm]
        apply norm_integral_le_of_norm_le
          (((hi.comp_add_right u).sub (hi.comp_add_right v)).norm.const_mul A)
        refine Filter.Eventually.of_forall fun x ↦ ?_
        simp only [← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_right (ha g x) (norm_nonneg _)
      _ ≤ C := by
        rw [integral_const_mul, show C = A * (|u - v| * B) by unfold C; ring]
        exact mul_le_mul_of_nonneg_left ((hb _).integral_dist_add_add_le u v) hA

lemma continuous_corr (hf : BVTest f) (hh : BVTest h) (L : Law G) :
    Continuous (corr L f h) :=
  ((hf.lipschitz_corr hh).choose_spec L).continuous

lemma integrable_corr (hf : BVTest f) (hh : BVTest h) (L : Law G) :
    Integrable (corr L f h) :=
  (hf.continuous_corr hh L).integrable_of_hasCompactSupport (hf.compact_corr hh L)

end BVTest

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
