module
public import OAI.NumberTheory.Beal.Klein.GeometryChart
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination

/-!
## Real lifting

Part of the finite exclusion of (3,4,7).

Choose b by IVT applied to J minus a target, then z algebraically
with the required seventh power. The polynomial identities give
the desired invariants up to a common scaling.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

open Phys

private lemma seventh (x : ℝ) : ∃ z : ℝ, z^7 = x := by
  rcases le_total 0 x with hx | hx
  · exact ⟨_, Real.rpow_inv_natCast_pow hx (by decide)⟩
  · refine ⟨-((-x)^((↑(7:ℕ):ℝ))⁻¹), ?_⟩
    rw [Odd.neg_pow (by decide), Real.rpow_inv_natCast_pow (neg_nonneg.mpr hx) (by decide), neg_neg]

private lemma arc_pos {b : ℝ} (hb : -1.06 ≤ b) (hb' : b ≤ -0.997) : 0 < H b 0 := by
  have h₃ : (-1.06:ℝ)^3 ≤ b^3 := (Odd.strictMono_pow (by decide)).monotone hb
  have h₂ : (0.997:ℝ)^2 ≤ b^2 := by nlinarith
  unfold H
  linarith

/-- Choose an arc either side of b=-1 according to the sign of Z. -/
private lemma chooseB (Z U : ℝ) (hZ : Z ≠ 0) :
    ∃ b : ℝ, b < 0 ∧ 0 < b*(b+1)*H b 0^7 / Z^7 ∧
      J b^2 = 12^3 * (b*(b+1)*H b 0^7 / Z^7) * U^4 := by
  let r (b : ℝ) := b*(b+1)*H b 0^7 / Z^7
  let f (b : ℝ) := J b - Real.sqrt (12^3 * r b * U^4)
  have cf : Continuous f := by
    unfold f r J H
    fun_prop
  have hf : 0 < f (-1) := by norm_num [f, J, r]
  obtain ⟨b, hb, hr, he⟩ : ∃ b : ℝ, b < 0 ∧ 0 < r b ∧ f b = 0 := by
    rcases hZ.lt_or_gt with hZ | hZ
    · have endpoint : f (-0.997) ≤ 0 :=
        sub_nonpos.mpr ((by norm_num [J] : J (-0.997:ℝ) ≤ 0).trans (Real.sqrt_nonneg _))
      obtain ⟨b, ⟨h₁,h₂⟩, e⟩ :=
        intermediate_value_Icc' (by norm_num) cf.continuousOn ⟨endpoint, hf.le⟩
      have hn : -1 ≠ b := fun h => hf.ne' (h ▸ e)
      have hb : b < 0 := by linarith
      have hh := arc_pos (by linarith) h₂
      exact ⟨b, hb, div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos hb (by linarith [lt_of_le_of_ne h₁ hn]))
        (pow_pos hh _)) (Odd.pow_neg (by decide) hZ), e⟩
    · have endpoint : f (-1.06) ≤ 0 :=
        sub_nonpos.mpr ((by norm_num [J] : J (-1.06:ℝ) ≤ 0).trans (Real.sqrt_nonneg _))
      obtain ⟨b, ⟨h₁,h₂⟩, e⟩ :=
        intermediate_value_Icc (by norm_num) cf.continuousOn ⟨endpoint, hf.le⟩
      have hn : b ≠ -1 := fun h => hf.ne' (h ▸ e)
      have hb : b < 0 := by linarith
      have hh := arc_pos h₁ (by linarith)
      exact ⟨b, hb, div_pos (mul_pos
        (mul_pos_of_neg_of_neg hb (by linarith [lt_of_le_of_ne h₂ hn]))
        (pow_pos hh _)) (pow_pos hZ _), e⟩
  refine ⟨b, hb, hr, ?_⟩
  have hj : J b = Real.sqrt (12^3 * r b * U^4) := sub_eq_zero.mp he
  rw [hj, Real.sq_sqrt (by positivity)]

private lemma arc_lift (Z U : ℝ) (hZ : Z ≠ 0) :
    ∃ v : Vec ℝ, q v = 0 ∧ 0 < h v / Z ∧
      t v ^ 3 = (h v / Z)^7 * (Z^7 - U^4) := by
  obtain ⟨b, hb, hr, hj⟩ := chooseB Z U hZ
  have hb0 := hb.ne
  obtain ⟨z, hz⟩ := seventh (-(b+1) / b^3)
  have he : 1+b+b^3*z^7 = 0 := by
    rw [hz, mul_div_cancel₀ _ (pow_ne_zero _ hb0)]
    ring
  let v : Vec ℝ := ⟨1,b*z^3,z⟩
  have hh : b^18 * h v^7 = b*(b+1)*H b 0^7 := calc
    _ = b^4 * (b^2 * h v)^7 := by ring
    _ = -(b^4 * z^7) * H b 0^7 := by
      rw [show b^2 * h v = _ from h_chart b z, he]
      ring
    _ = _ := by linear_combination -(b * H b 0 ^ 7) * he
  have he' : b^18 * (h v / Z)^7 = b*(b+1)*H b 0^7 / Z^7 := by
    rw [div_pow, ← mul_div_assoc, hh]
  have hv : 0 < h v / Z := Odd.pow_pos_iff (n := 7) (by decide) |>.mp <|
    pos_of_mul_pos_right (he'.symm ▸ hr) (by positivity)
  refine ⟨v, ?_, hv, ?_⟩
  · simp [q, v, K_chart, he]
  have ht : 12^3 * b^18 * t v^3 = S b 0^3 := by
    have hT : b^6 * T v = S b 0 := by simpa only [he] using T_chart b z
    rw [← hT]
    unfold t
    ring
  apply mul_left_cancel₀ (show 12^3 * b^18 ≠ 0 by positivity)
  rw [ht, mul_assoc (12^3) (b^18), ← mul_assoc (b^18), he']
  have hj' := J_sq b
  rw [hj] at hj'
  have hx := div_mul_cancel₀ (b*(b+1)*H b 0^7) (pow_ne_zero 7 hZ)
  linear_combination hj' - 12^3*hx

variable [PhysicalTheory]

private lemma scaled_lift (Z U V : ℝ) (hZ : Z ≠ 0) (he : U^4 + V^3 = Z^7) :
    ∃ v : Vec ℝ, invs v = ⟨0, Z, V, U^2⟩ := by
  obtain ⟨w,hq,hpos,ht⟩ := arc_lift Z U hZ
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a^6 = (h w / Z)⁻¹ :=
    ⟨_, Real.rpow_inv_natCast_pow (inv_pos.mpr hpos).le (by decide)⟩
  have hah : a^6 * (h w / Z) = 1 := by rw [ha, inv_mul_cancel₀ hpos.ne']
  have hh : a^6 * h w = Z := by
    rw [← mul_div_assoc, div_eq_one_iff_eq hZ] at hah
    exact hah
  have hatt : a^14 * t w = V := by
    apply (Odd.strictMono_pow (n := 3) (by decide)).injective
    change (a^14 * t w)^3 = V^3
    rw [mul_pow, ht, ← pow_mul, show (14:ℕ)*3 = 6*7 by decide, pow_mul, ← mul_assoc,
      ← mul_pow, hah, one_pow, one_mul]
    exact sub_eq_of_eq_add' he.symm
  let v := w.scale a
  have hi : invs v = ⟨0, Z, V, a^21*j w⟩ := by
    rw [PhysicalTheory.hom, hq, mul_zero, hh, hatt]
  have hqv : q v = 0 := congrArg InvData.q hi
  have hhv : h v = Z := congrArg InvData.h hi
  have htv : t v = V := congrArg InvData.t hi
  have hj : j v ^ 2 = (U^2)^2 := by
    rw [PhysicalTheory.syzygy, hqv, hhv, htv]
    unfold InvData.rhs
    linear_combination -he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hj with hj | hj
  · exact ⟨v, by simp only [invs, hqv, hhv, htv, hj]⟩
  · refine ⟨v.scale (-1), ?_⟩
    rw [PhysicalTheory.hom, hqv, hhv, htv, hj]
    norm_num

theorem lift (s : Solution) : ∃ v, Lifted s v := by
  obtain ⟨v,hv⟩ := scaled_lift s.z s.u s.v (by exact_mod_cast s.z0) (by exact_mod_cast s.eqn)
  refine ⟨v, hv, ?_⟩
  rcases PhysicalTheory.lower v with hq | hh | ht
  · rw [show q v = 0 from congrArg InvData.q hv] at hq
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    exact hq.trans (by norm_num)
  · rw [show h v = s.z from congrArg InvData.h hv] at hh
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    apply hh.trans
    apply le_of_pow_le_pow_left₀ (n := 7) (by decide) (by positivity)
    have hz : |(s.z:ℝ)^7| ≤ 2^240 := by
      have hh' := (Nat.cast_le (α := ℝ)).mpr s.zb
      rw [Nat.cast_pow] at hh'
      simpa using hh'
    rw [mul_pow, ← abs_pow]
    exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans (by norm_num)
  · rw [show t v = s.v from congrArg InvData.t hv] at ht
    apply le_of_pow_le_pow_left₀ (n := 7) (by decide) (by positivity)
    apply ht.trans
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    have hv' : |(s.v:ℝ)^3| ≤ 2^240 := by
      have hh' := (Nat.cast_le (α := ℝ)).mpr s.vb
      rw [Nat.cast_pow] at hh'
      simpa using hh'
    rw [mul_pow, ← abs_pow]
    exact (mul_le_mul_of_nonneg_left hv' (by positivity)).trans (by norm_num)

end OAI.NumberTheory.Beal.Klein.Geo
