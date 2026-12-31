module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Singular

/-! # Common slope of the diagonal losses -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open _root_.Matrix _root_.MeasureTheory Filter
open scoped ComplexOrder Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}

lemma Spectrum.net_rect (R : Spectrum ι) (s r) (z : R.Time) :
    R.net (rect s r) z = (Real.exp s + Real.exp r / Age.u z) • 1 := by
  rw [Spectrum.net, rect_prec, Spectrum.graph, Matrix.mul_assoc,
    fromBlocks_mul_fromRows, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows]
  simp only [Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul,
    conjTranspose_one, conjTranspose_neg, conjTranspose_smul, star_trivial, Matrix.mul_neg,
    neg_mul_neg, Matrix.smul_mul, Matrix.mul_smul, R.unitary, smul_smul, smul_zero, neg_zero]
  rw [add_smul, ← (show Age.rt z ^ 2 = Age.u z from vol_sq _), div_eq_mul_inv, ← inv_pow]
  ring_nf

lemma detect_tiny {W : Set R.Time} {z} (w : W ∈ 𝓝 z)
    {a b : ℝ}
    (h : ∀ f, R.Tile f → (∀ y, f y ≠ 0 → y ∈ W) → Age.V f * a ≤ Age.H f * b) :
    Age.u z * a ≤ b := by
  by_contra! bad
  obtain ⟨f,F,_,p,s⟩ := tiny_tile (inter_mem w
    ((Age.continuous_u.mul continuous_const).continuousAt (lt_mem_nhds bad)))
  apply not_lt_of_ge (h f F (fun y hy => (s y hy).1))
  have pos y (hy : f y ≠ 0) : 0 < Age.u y * f y * a - f y * b := by
    have q : b < Age.u y * a := (s y hy).2
    rw [mul_comm (Age.u y), mul_assoc, ← mul_sub]
    exact mul_pos ((F.nonneg y).lt_of_ne (Ne.symm hy)) (sub_pos.mpr q)
  rw [← sub_pos, Age.H_def, Age.V_def, ← integral_mul_const, ← integral_mul_const,
    ← integral_sub (f.integrable_u.mul_const _) (f.integrable.mul_const _)]
  refine integral_pos_of_integrable_nonneg_nonzero
    (((Age.continuous_u.mul F.continuous).mul continuous_const).sub
      (F.continuous.mul continuous_const))
    ((f.integrable_u.mul_const _).sub (f.integrable.mul_const _))
    (fun y => ?_) (pos z p.ne').ne'
  by_cases hy : f y = 0
  · change 0 ≤ Age.u y * f y * _ - _
    simp [hy]
  exact (pos y hy).le

namespace Study

variable [Nonempty ι] (S : Study R) {s r : ℝ}

lemma rect_small (hs : s < 0) (hr : r < 0) : S.Small (rect s r) := by
  refine ⟨0, ?_⟩
  simp_rw [Shot.view_rect]
  exact S.reach hs hr tendsto_const_nhds tendsto_const_nhds

lemma windfall (hs : s < 0) (hr : r < 0) {z : R.Time} {a} (ha : a < 0)
    (gain : Real.exp a < Real.exp s + Real.exp r / Age.u z) :
    Age.u z * (S.H a - S.H s) ≤ S.V r := by
  have g : (R.net (rect s r) z - Real.exp a • 1).PosDef := by
    rw [Spectrum.net_rect, ← sub_smul]
    exact PosDef.one.smul (sub_pos.mpr gain)
  obtain ⟨W,w,u⟩ := S.singular (S.rect_small hs hr) ha g
  apply detect_tiny w
  intro f F sf
  specialize u f F sf
  simp_rw [Shot.view_rect] at u
  have h := u.test (S.axial hs hr tendsto_const_nhds tendsto_const_nhds F).neg
  linarith

lemma relation_le (hs : s < 0) (hr : r < 0) :
    S.H s / Real.exp s ≤ S.V r / Real.exp r := by
  let z := R.shift (r-s)
  have g : Age.u z * S.H s ≤ S.V r := by
    rw [← sub_zero (S.H s)]
    refine le_of_tendsto ((S.left_h.const_sub _).const_mul _) ?_
    filter_upwards [eventually_lt_atBot 0] with a ha
    apply S.windfall ha hr hs
    change _ < _ + Real.exp r / Real.exp (r-s)
    rw [← Real.exp_sub, sub_sub_cancel]
    exact lt_add_of_pos_left _ (Real.exp_pos _)
  change Real.exp (r-s) * _ ≤ _ at g
  rw [Real.exp_sub, div_mul_eq_mul_div, mul_comm _ (S.H s), ← div_mul_eq_mul_div] at g
  exact (le_div_iff₀ (Real.exp_pos _)).mpr g

lemma relation (hs : s < 0) (hr : r < 0) :
    S.H s / Real.exp s = S.V r / Real.exp r := by
  have v : S.flip.V = S.H := S.flip.flip_H.symm
  refine le_antisymm (S.relation_le hs hr) ?_
  rw [← S.flip_H, ← v]
  exact S.flip.relation_le hr hs

omit [Nonempty ι] in
private lemma tip_exp {f : ℝ → ℝ} {k : ℝ} (h : ∀ x, x < 0 → f x = k * Real.exp x) :
    tip f = k * Jθ := by
  rw [Jθ, ← tip_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)] at hx
  rcases hx.2.lt_or_eq with hx|rfl
  · simp only [h _ hx]
  · simp

def slope := S.i / (4*Jθ)

theorem line (hs : s < 0) (hr : r < 0) :
    S.H s = S.slope * Real.exp s ∧ S.V r = S.slope * Real.exp r := by
  let k := S.V r / Real.exp r
  have hh x (hx : x < 0) : S.H x = k * Real.exp x :=
    (div_eq_iff (Real.exp_pos _).ne').mp (S.relation hx hr)
  have hv x (hx : x < 0) : S.V x = k * Real.exp x :=
    (div_eq_iff (Real.exp_pos _).ne').mp ((S.relation hs hx).symm.trans (S.relation hs hr))
  have c : S.slope = k := by
    rw [slope, div_eq_iff (mul_ne_zero (by norm_num) Jθ_pos.ne'), S.trace,
      tip_exp hh, tip_exp hv]
    ring
  rw [c]
  exact ⟨hh _ hs, hv _ hr⟩

lemma nn_slope : 0 ≤ S.slope := by
  have h : (-1 : ℝ) < 0 := by norm_num
  exact nonneg_of_mul_nonneg_left ((S.line h h).1 ▸ S.nn_h h) (Real.exp_pos (-1))

end Study

end OAI.NumberTheory.Langlands.BlochKato.SR
