module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Patchwork.Patchwork

/-!
# Ramps near the dividing level

The pitch is only holomorphic near the wide tube. For a ramp with
transition near the center we get global liftability, and use the
global Lipschitz estimate on pitch to check price disks, distinguishing
centers in the tube from centers outside.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Patchwork

set_option autoImplicit false

noncomputable section

open ZoomCalc

open T.Glide

section
variable [Zoom] {a : Ann K} {w : ℝ} (h : a.Regular w) {x : K4}

include h

public lemma pitch_gap {c : K} (hx : |a.level x| ≤ a.a * c) :
    |a.pitch x - a.p₀| ≤ c + a.quiet / 8 := by
  rw [Ann.level, Ann.x, abs_mul, abs_of_pos h.a.pos] at hx
  have d := le_of_mul_le_mul_left hx h.a.pos
  exact (abs_sub_le _ a.pdag _).trans (add_le_add d h.pdag)

public lemma level_change {y : K4} {p : ℝ} (d : High p (y - x)) :
    High (p - w) (a.level y - a.level x) := by
  let c := ∑ i, |y i - x i|
  have lip := h.pitch_lip y x c (fun i => Finset.single_le_sum
    (f := fun j => |y j - x j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hc : High p c := High.sum fun i _ => (d.apply i).abs
  have hp : High (p - w) (a.pitch y - a.pitch x) := by
    have k : High (p - w) (100 * c / a.len) := by
      simpa only [sub_eq_add_neg, div_eq_mul_inv, zero_add] using
        ((Price.ofNat 100).mul_high hc).mul_price h.len.inv
    exact k.of_abs_le (lip.trans (le_abs_self _))
  have pa : Price 0 a.a := Price.one.of_abs_le (by simpa [abs_of_pos h.a.pos] using h.a_le)
  rw [Ann.level, Ann.level, Ann.x, Ann.x, ← mul_sub, sub_sub_sub_cancel_right]
  simpa only [zero_add] using pa.mul_high hp

omit h in
lemma middle {t α δ k : K} (ha : |α| ≤ k) (hb : |α + δ| ≤ k)
    (lo : 0 < (t - α) / δ) (hi : (t - α) / δ < 1) : |t| ≤ k := by
  rw [abs_le] at *
  rcases lt_trichotomy 0 δ with p | e | n
  · rw [lt_div_iff₀ p] at lo
    rw [div_lt_iff₀ p] at hi
    constructor <;> linarith
  · simp [← e] at lo
  · rw [lt_div_iff_of_neg n] at lo
    rw [div_lt_iff_of_neg n] at hi
    constructor <;> linarith

omit h in
public lemma mask_zero {t s : K} (hs : s ≤ 0) (d : High 0 (t - s)) : K.smoothTransition t = 0 := by
  by_cases ht : t ≤ 0
  · exact K.smoothTransition.zero_of_nonpos ht
  · apply K.smoothTransition.zero_of_small
    exact d.of_abs_le (by rw [abs_of_pos (not_le.mp ht)]; linarith [le_abs_self (t - s)])

omit h in
public lemma mask_one {t s : K} (hs : 1 ≤ s) (d : High 0 (t - s)) : K.smoothTransition t = 1 := by
  by_cases ht : 1 ≤ t
  · exact K.smoothTransition.one_of_one_le ht
  · apply K.smoothTransition.one_of_small
    exact d.of_abs_le (by rw [abs_of_pos (sub_pos.mpr (not_le.mp ht))]; linarith [neg_le_abs (t - s)])

lemma ramp [ElemTheory] {r : ℝ} {α δ : K}
    (ha : |α| ≤ a.a * a.wide / 2) (hb : |α + δ| ≤ a.a * a.wide / 2) (hr : 0 ≤ r) (p : Price (-r) δ⁻¹) :
    UniformZ (2 * w + r) (fun x => K.smoothTransition ((a.level x - α) / δ)) := by
  constructor
  · unfold Ann.level Ann.x
    simp_rw [div_eq_mul_inv]
    exact ((((LiftsOn.const _).mul (h.pitch_lifts.sub (.const _))).sub (.const _)).mul
      (.const _)).smoothTransition
  · intro x
    let f := fun x => (a.level x - α) / δ
    have d {y} (hy : y ∈ disc (2 * w + r) x) : High 0 (f y - f x) := by
      unfold f
      rw [← sub_div, sub_sub_sub_cancel_right, div_eq_mul_inv]
      exact ((level_change h hy).mul_price p).mono (by linarith [h.width])
    by_cases lo : f x ≤ 0
    · exact (Hol.const 0).congr (fun _ hy => (mask_zero lo (d hy)).symm)
    by_cases hi : 1 ≤ f x
    · exact (Hol.const 1).congr (fun _ hy => (mask_one hi (d hy)).symm)
    have mid := middle ha hb (not_le.mp lo) (not_le.mp hi)
    rw [mul_div_assoc] at mid
    have hx : x ∈ a.tube := lt_of_le_of_lt (pitch_gap h mid)
      (by linarith [h.near_small, h.quiet_small, h.wide.pos])
    refine (hol_smoothTransition (f x)).comp (f := f) ?_ (fun _ hy => d hy)
    have pitch := (h.pitch_reg.hol x hx).mono (disc_anti (show w ≤ 2 * w + r by linarith [h.width]))
    unfold f Ann.level Ann.x
    simp_rw [div_eq_mul_inv]
    exact (((Hol.const _).mul (pitch.sub (.const _))).sub (.const _)).mul (.const _)

end

public theorem theory [ArcTheory] [ElemTheory] : RepairTheory where
  law h V := law h V
  central h V x hx := by
    rw [mul_div_assoc] at hx
    exact (law h.toRegular V).inner x ((pitch_gap h hx).trans (by linarith [h.quiet.pos]))
  ramp h := ramp h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Silo.Warden.Patchwork.theory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Patchwork
