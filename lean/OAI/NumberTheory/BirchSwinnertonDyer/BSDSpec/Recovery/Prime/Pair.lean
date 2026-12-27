module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Correlation
import OAI.NumberTheory.BirchSwinnertonDyer.Test
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Opposed boxes

The BV test, its masses and its correlations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Prime

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD P1 Common MeasureTheory Set Real

variable {G : Type}

open Classical in
def block (b c : ℝ) (g k : G) : ℝ → ℝ :=
  (Ioc b c).indicator (fun _ => if k = g then 1 else 0)

lemma block_BV (b c : ℝ) (g : G) : BVTest (block b c g) :=
  ⟨fun _ => HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (support_indicator_subset.trans Ioc_subset_Icc_self),
    fun _ => .indicator_const inferInstance _⟩

lemma block_out (b c : ℝ) {g k : G} (hk : k ≠ g) (x : ℝ) : block b c g k x = 0 := by
  simp [block,hk]

lemma mass_block [Finite G] {b c : ℝ} (hle : b ≤ c) (g : G) {s : ℝ} (hs : s ≠ 0) :
    mass (block b c g) s =
      (Nat.card G : ℝ)⁻¹ * (s⁻¹ * (exp (s*c) - exp (s*b))) := by
  let := Fintype.ofFinite G
  rw [mass_def, Finset.sum_eq_single g]
  · congr 1
    rw [← integral_exp, ← smul_eq_mul, ← intervalIntegral.integral_comp_mul_left _ hs,
      intervalIntegral.integral_of_le hle, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Ioc b c <;> simp [block,hx]
  · intro k _ hk; simp [block_out _ _ hk]
  · simp

def patch (b c d e t : ℝ) : ℝ :=
  ∫ x in Ioc b c, (Ioc d e).indicator (fun _ => (1:ℝ)) (x+t)

lemma patch_eq (b c d e t : ℝ) :
    patch b c d e t = max (min c (e-t) - max b (d-t)) 0 := by
  have f : (fun x => (Ioc d e).indicator (fun _ => (1:ℝ)) (x+t)) =
      (Ioc (d-t) (e-t)).indicator (fun _ => (1:ℝ)) := by
    ext x
    simp only [indicator,mem_Ioc, sub_lt_iff_lt_add, le_sub_iff_add_le]
  rw [patch,f,setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc]
  simp [measureReal_def, ENNReal.toReal_ofReal']

variable [Group G] [Finite G]

lemma size_pos : 0 < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos

lemma corr_block (L : Law G) (b c d e : ℝ) (g h : G) (t : ℝ) :
    (Nat.card G : ℝ) * corr L (block b c g) (block d e h) t =
      L (h * g⁻¹) * patch b c d e t := by
  let := Fintype.ofFinite G
  rw [corr_def, Law.expect_eq]
  have eqn (k : G) :
      (∑ l, ∫ x, block b c g l x * block d e h (k*l) (x+t)) =
        ∫ x, block b c g g x * block d e h (k*g) (x+t) :=
    Finset.sum_eq_single_of_mem g (Finset.mem_univ _)
      (fun l _ hl => by simp [block_out b c hl])
  simp_rw [eqn]
  rw [Finset.sum_eq_single (h*g⁻¹)]
  · rw [inv_mul_cancel_right, smul_eq_mul, mul_left_comm,
      mul_inv_cancel_left₀ size_pos.ne']
    rw [patch, ← integral_indicator measurableSet_Ioc]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Ioc b c <;> simp [block,hx]
  · intro k _ hk
    have : k*g ≠ h := fun hh => hk (by rw [← hh,mul_inv_cancel_right])
    simp [block_out _ _ this]
  · simp

structure Pair where
  T : ℝ
  a : ℝ
  pos : 0 < a
  small : a ≤ 2
  big : 4000 ≤ exp (T/2)

namespace Pair

variable (b : Pair)

abbrev W : ℝ := exp (b.T/2)

lemma W_pos : 0 < b.W := exp_pos _

lemma sep : 4*b.a ≤ b.T := by
  have : exp 4 ≤ b.W := calc
    _ = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
    _ ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
    _ ≤ 4000 := by norm_num
    _ ≤ _ := b.big
  linarith [exp_le_exp.mp this, b.small]

def test (g : G) :=
  block 0 b.a (1 : G) + (-1 : ℝ) • block (b.T - b.a) b.T g

omit [Finite G] in
lemma bv (g : G) : BVTest (b.test g) :=
  (block_BV ..).add ((block_BV ..).smul _)

def credit : ℝ :=
  (2 * (1 - exp (-(b.a/2))) * (1 - exp (b.a/2) / b.W)) ^ 2

private lemma mass_eq (g : G) {s : ℝ} (hs : s ≠ 0) :
    mass (b.test g) s =
      ((exp (s*b.a)-1) * (1 - exp (s*b.T) / exp (s*b.a))) / s / Nat.card G := by
  unfold test
  rw [(block_BV ..).mass_add ((block_BV ..).smul _), mass_smul, mass_block b.pos.le _ hs,
    mass_block (sub_le_self _ b.pos.le) _ hs, mul_zero, exp_zero,
    mul_sub s, exp_sub]
  have h : 0 < (Nat.card G : ℝ) := size_pos
  field_simp; ring

lemma masses (g : G) :
    -(Nat.card G : ℝ) * (mass (b.test g) (1/2) * mass (b.test g) (-1/2)) =
      b.credit * b.W / Nat.card G := by
  rw [b.mass_eq _ (by norm_num), b.mass_eq _ (by norm_num)]
  simp only [neg_div, neg_mul, one_div_mul_eq_div, exp_neg, credit, W]
  have h : 0 < (Nat.card G : ℝ) := size_pos
  field_simp; ring

/-- Positive-time overlap of first box against second. -/
abbrev hit (t : ℝ) := patch 0 b.a (b.T-b.a) b.T t

lemma hit_le (t : ℝ) : b.hit t ≤ b.a := by
  rw [hit,patch_eq]
  exact max_le (sub_le_self _ (le_max_left ..) |>.trans (min_le_left ..)) b.pos.le

lemma hit_out {t : ℝ} (ht : t ≤ b.T - 2*b.a) : b.hit t = 0 := by
  rw [hit, patch_eq]
  exact max_eq_right (sub_nonpos.mpr ((min_le_left ..).trans
    (le_max_of_le_right (by linarith))))

lemma gauge (g : G) (L : Law G) {t : ℝ} (ht : 0 ≤ t) :
    Nat.card G * corr L (b.test g) (b.test g) t =
      2 * L 1 * max (b.a - t) 0 - L g * b.hit t := by
  rw [show corr L (b.test g) (b.test g) t =
      corr L (block 0 b.a 1) (b.test g) t +
      corr L ((-1:ℝ) • block (b.T-b.a) b.T g) (b.test g) t from
    (block_BV ..).corr_add_left ((block_BV ..).smul _) (b.bv g) L t, corr_smul_left]
  unfold test
  simp only [(block_BV ..).corr_add_right (block_BV ..) ((block_BV ..).smul _),
    corr_smul_right, neg_one_mul, mul_add, mul_neg, corr_block, inv_one, mul_one, mul_inv_cancel]
  have self (x y : ℝ) (h : y-x=b.a) : patch x y x y t = max (b.a-t) 0 := by
    rw [patch_eq, min_eq_right (sub_le_self _ ht), max_eq_left (sub_le_self _ ht),
      sub_right_comm, h]
  have miss : patch (b.T-b.a) b.T 0 b.a t = 0 := by
    rw [patch_eq]
    exact max_eq_right (sub_nonpos.mpr ((min_le_right ..).trans
      (le_max_of_le_left (by linarith [b.pos,b.sep]))))
  rw [self 0 b.a (by ring),miss,self (b.T-b.a) b.T (by ring)]
  unfold hit; ring

lemma gauge_zero (g : G) (L : Law G) :
    corr L (b.test g) (b.test g) 0 = (2*b.a/Nat.card G) * L 1 := by
  rw [div_mul_eq_mul_div, eq_div_iff size_pos.ne', mul_comm, b.gauge _ _ le_rfl,
    b.hit_out (by linarith [b.pos,b.sep]), sub_zero, max_eq_left b.pos.le]
  ring

/-- Modulation deficit for the Gamma estimate. -/
lemma drop (g : G) {t : ℝ} (ht : 0 ≤ t) :
    2*b.a/Nat.card G - corr (Law.point 1) (b.test g) (b.test g) t ≤
      2*t/Nat.card G := by
  classical
  rw [le_div_iff₀ size_pos, sub_mul, div_mul_cancel₀ _ size_pos.ne',
    mul_comm (corr ..), b.gauge _ _ ht, Law.point_apply, _root_.ite_eq_left rfl, Law.point_apply]
  have hc := b.hit_le t
  by_cases h : t ≤ b.T - 2*b.a
  · rw [b.hit_out h,mul_zero]
    linarith [le_max_left (b.a-t) (0:ℝ)]
  · split <;> linarith [b.sep,b.pos,le_max_right (b.a-t) (0:ℝ)]

private lemma credit_lower (c : ℝ) (hc : 0 ≤ c)
    (h : 1 ≤ (1-c)*exp (b.a/2)) : (2*c*0.999)^2 ≤ b.credit := by
  have ha : c ≤ 1 - exp (-(b.a/2)) := by
    rw [le_sub_comm, exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
    exact h
  have hw : 0.999 ≤ 1 - exp (b.a/2) / b.W := by
    rw [le_sub_comm, div_le_iff₀ b.W_pos]
    calc
      _ ≤ exp 1 := exp_le_exp.mpr (by linarith [b.small])
      _ ≤ _ := by
        have : 4000 ≤ b.W := b.big
        linarith [exp_one_lt_three]
  unfold credit
  gcongr; linarith

lemma credit_big (ha : b.a = 2) : 1.59 ≤ b.credit := by
  refine le_trans (by norm_num) (b.credit_lower 0.632 (by norm_num) ?_)
  rw [ha]
  norm_num
  linarith [exp_one_gt_d9]

lemma credit_short (ha : b.a = 1/2) : 0.1 ≤ b.credit := by
  refine le_trans (by norm_num) (b.credit_lower 0.2 (by norm_num) ?_)
  linarith [add_one_le_exp (b.a/2)]

end Pair
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Prime
