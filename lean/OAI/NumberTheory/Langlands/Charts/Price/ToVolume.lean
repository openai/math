module

public import OAI.NumberTheory.Langlands.Charts.ApplyKernel
import OAI.NumberTheory.Langlands.Row.Proj
import OAI.NumberTheory.Langlands.Charts.Price.Good.Pricing
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Projection volumes of a priced seam

We take the limit after subtracting the middle-row rank. Comparison with a
padded chart gives finiteness, then all rules pass at first order.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Charts.Price
open scoped Ac
open Filter Topology

variable {C : Ac} [Tensor C] [Rows C] {H : Charts C} {A B D E : Row C}

def lin (P : H.Price) (x : H A) (f : A.Proj B) (J : ℝ) :=
  J * (P x f.hom (H.origin _) J - B.dim)

namespace Good

open ArithmeticGeometry.Langlands

variable {P : H.Price} (p : P.Good) {J : ℝ}
include p


private theorem post (h : A.Same B) (k : B.Same D) (x : H A)
    (f : Mor A.obj B.obj) (g : Mor B.obj D.obj) (hJ : 0 < J) :
    P x (f ≫ₐ g) (H.origin D) J ≤ P x f (H.origin B) J :=
  P.okRight.mono k h (p.upper.origin k g) _ _ hJ

private theorem post_iso (h : A.Same B) (x : H A) (f : Mor A.obj B.obj) (e : B.Iso D)
    (hJ : 0 < J) :
    P x (f ≫ₐ e.hom) (H.origin D) J = P x f (H.origin B) J := by
  refine le_antisymm (p.post h e.same x f e.hom hJ) ?_
  have w := p.post (h.trans e.same) e.same.symm x (f ≫ₐ e.hom) e.inv hJ
  rwa [Mor.seq_assoc, e.hom_inv, Mor.seq_aid] at w

omit p in
private theorem upper_iso (h : A.Same B) {y z : H B}
    (w : P.Right.Iso y (.refl _) z)
    (x : H A) (f : Mor A.obj B.obj) (hJ : 0 < J) :
    P x f z J = P x f y J := by
  have w₁ : P.Right y (aid _) z := w.1
  have w₂ : P.Right z (aid _) y := w.2
  have r := P.okRight.mono .rfl h w₁ f x hJ
  have s := P.okRight.mono .rfl h w₂ f x hJ
  rw [Mor.seq_aid] at r s
  exact le_antisymm r s

private theorem origin_sum_le (h : A.Same B) (x : H h.sum) (e : h.sum.Iso h.sum)
    (hJ : 0 < J) :
    P x (aid _) (H.origin _) J ≤
      P x (e.hom ≫ₐ bip.fst) (H.origin A) J + P x (e.hom ≫ₐ bip.snd) (H.origin B) J := by
  rw [← p.post_iso .rfl x _ e hJ, Mor.aid_seq, upper_iso .rfl (p.theoryRight.sum_origin h) _ _ hJ]
  apply le_trans _ (p.lift_le h h.left.symm _ _ _ _ _ hJ)
  apply le_of_eq
  congr 1
  apply bip.ext_in <;> simp

private theorem origin_anti (h : A.Same B) (x : H A) (y : H B)
    (f : Mor A.obj B.obj) (hJ : 1 ≤ J) :
    J * (P x f y J - B.dim) ≤ P x f y 1 - B.dim := by
  simpa using p.anti_lin h .rfl x f (aid _) y zero_lt_one hJ

private theorem chart_lower (x : H A) (hJ : 1 ≤ J) :
    A.dim - P (H.origin A) (aid _) x 1 ≤ J * (P x (aid _) (H.origin A) J - A.dim) := by
  have h0 := zero_lt_one.trans_le hJ
  have h := p.sew_lin .rfl .rfl x (aid _) (aid _) x h0 h0
  rw [Mor.seq_aid, p.partner _ (add_pos h0 h0)] at h
  linarith only [h, p.origin_anti .rfl (H.origin A) x (aid _) hJ]

private theorem lower_lin (x : H A) (f : A.Proj B) :
    ∃ c : ℝ, ∀ᶠ J in atTop, c ≤ P.lin x f J := by
  obtain ⟨e, he⟩ := f.exists_pad
  let h := f.same
  let y : H h.sum := H.sum h x (H.origin B)
  refine ⟨(h.sum.dim - P (H.origin h.sum) (aid _) y 1) -
    (P y (e.hom ≫ₐ bip.fst) (H.origin A) 1 - A.dim), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with J hJ
  have h0 := zero_lt_one.trans_le hJ
  have h₁ := p.origin_sum_le h y e h0
  rw [he] at h₁
  have h₂ := p.chart_lower y hJ
  have h₃ := p.origin_anti h.left.symm y (H.origin A) (e.hom ≫ₐ bip.fst) hJ
  have w : P.Left y bip.fst x := p.lower.fst ..
  have h₄ := P.okLeft.mono h.left.symm h w f.hom (H.origin B) h0
  rw [Row.dim_sum] at h₂ ⊢
  unfold lin
  linear_combination J * h₁ + h₂ + h₃ + J * h₄

/-- Lower image endpoint. -/
def im (x : H A) (f : A.Proj B) : p.L B := ⟨A, f.same, x, f.hom⟩

def vol (x : H A) (f : A.Proj B) :=
  (p.kernel B).v (p.im x f) (p.up (H.origin _)) * B.dim

theorem tendsto_lin (x : H A) (f : A.Proj B) :
    Tendsto (P.lin x f) atTop (𝓝 (p.vol x f)) := by
  have e (J) :
      (p.kernel B).p J (p.im x f) (p.up (H.origin _)) * B.dim = P.lin x f J := by
    rw [Seam.Kernel.p, p.kernel_up]
    simp only [im, lin]
    have := B.dim_pos.ne'
    field_simp
  obtain ⟨c, h⟩ := p.lower_lin x f
  refine (((p.kernel B).tendsto_p_of_lb (p.im x f) (p.up (H.origin _))
    (c / B.dim) ?_).mul_const _).congr
    e
  filter_upwards [h] with J hJ
  rwa [div_le_iff₀ B.dim_pos, e]

omit p in
private theorem exp_lin (t : ℝ) :
    Tendsto (fun J => J * (Real.exp (t / J) - 1)) atTop (𝓝 t) := by
  have h : HasDerivAt (fun x => Real.exp (t * x)) t 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul t).exp
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsGT_le_nhdsNE _)
  simpa [Function.comp_def, div_eq_mul_inv] using
    ((hasDerivAt_iff_tendsto_slope_zero.mp h).comp hi)

theorem tendsto_price (x : H A) (f : A.Proj B) :
    Tendsto (fun J => P x f.hom (H.origin B) J) atTop (𝓝 B.dim) := by
  rw [← zero_add B.dim]
  refine (((p.tendsto_lin x f).div_atTop tendsto_id).add_const _).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with J hJ
  simp [lin, mul_div_cancel_left₀ _ hJ.ne']

def volume : H.Volume where
  W := P.Left
  theory := p.theoryLeft
  val := p.vol
  origin A := by
    change (p.kernel A).v (p.down (H.origin A)) _ * _ = _
    rw [(p.paired _).v_eq, zero_mul]
  shift x f t := by
    apply tendsto_nhds_unique (p.tendsto_lin ..)
    refine ((p.tendsto_lin x f).add ((p.tendsto_price x f).mul (exp_lin t))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with J hJ
    unfold lin
    rw [p.shift_left f.same _ _ _ _ hJ]
    ring
  pre w f g he := by
    apply le_of_tendsto_of_tendsto (p.tendsto_lin ..) (p.tendsto_lin ..)
    filter_upwards [eventually_gt_atTop 0] with J hJ
    unfold lin
    rw [he]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub (P.okLeft.mono (f.same.trans g.same.symm) g.same w _ _ hJ) le_rfl) hJ.le
  post x f e := by
    apply tendsto_nhds_unique (p.tendsto_lin ..)
    refine (p.tendsto_lin x f).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with J hJ
    unfold lin
    rw [← p.post_iso f.same x f.hom e hJ, e.dim_eq]
    rfl
  mul x y f g := by
    apply tendsto_nhds_unique (p.tendsto_lin ..)
    refine (((p.tendsto_price y g).mul (p.tendsto_lin x f)).add
      ((p.tendsto_lin y g).const_mul _)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with J hJ
    dsimp only [lin, Row.Proj.mul]
    rw [upper_iso (f.same.mul g.same) (p.upper.mul_origin ..) _ _ hJ,
      p.mul f.same g.same _ _ _ _ _ _ hJ, Row.dim_mul]
    ring
  sum x y f g h k := by
    apply tendsto_nhds_unique (p.tendsto_lin ..)
    refine ((p.tendsto_lin x f).add (p.tendsto_lin y g)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with J hJ
    dsimp only [lin, Row.Proj.sum]
    rw [upper_iso (f.sum g h k).same (p.theoryRight.sum_origin _) _ _ hJ,
      p.sum h k f.same _ _ _ _ _ _ hJ, Row.dim_sum]
    ring
  tri x y f g h k r h₁ h₂ hz := by
    apply le_of_tendsto_of_tendsto ((p.tendsto_lin ..).add (p.tendsto_lin ..))
      (p.tendsto_lin ..)
    filter_upwards [eventually_gt_atTop 0] with J hJ
    unfold lin
    rw [← mul_add, upper_iso r.same (p.theoryRight.sum_origin _) _ _ hJ, Row.dim_sum, ← h₁, ← h₂]
    apply mul_le_mul_of_nonneg_left _ hJ.le
    rw [sub_add_sub_comm]
    exact sub_le_sub (p.face h k f.same _ _ _ _ _ (.inr hz) hJ) le_rfl

open Seam

theorem kernel_v_im (x : H A) (f : A.Proj B) :
    (p.kernel B).v (p.im x f) (p.up (H.origin _)) = p.volume.v x f :=
  (mul_div_cancel_right₀ _ B.dim_pos.ne').symm

theorem kernel_v_down (x : H A) :
    (p.kernel A).v (p.down x) (p.up (H.origin A)) = p.volume.v x (.refl A) :=
  p.kernel_v_im x (.refl A)

theorem kernel_v_join (x y : H A) :
    (p.kernel A).v (Side.join (p.down x) (p.down y)) (p.up (H.origin _)) =
      p.volume.v (H.sum .rfl x y) (.fold _) :=
  p.kernel_v_im (H.sum .rfl x y) (.fold _)

theorem kernel_v (x y : H A) :
    (p.kernel A).v (p.down x) (p.up y) =
      p.volume.v x (.refl A) - p.volume.v y (.refl A) := by
  rw [← p.kernel_v_down, ← p.kernel_v_down]
  linarith only [(p.paired y).v_eq, (p.kernel A).split (p.paired y).root.anch
    (p.paired x).root.anch (p.paired (H.origin A)).rev.root.anch (p.paired y).rev.root.anch]

theorem bound_first (x y : H A) (hJ : 0 < J) :
    p.volume.v x (.refl A) - p.volume.v y (.refl A) ≤ J * (P.Q x y J - 1) := by
  rw [← p.kernel_v, ← p.kernel_pair]
  exact (p.kernel A).v_le (p.paired x).root.anch (p.paired y).rev.root.anch hJ

private theorem gap_le (x y : H A) (hJ : 0 < J) :
    p.volume.gap x y ≤ J * P.Q x y J := by
  let K := p.kernel A
  have hy := p.paired y
  have hz := hy.root.anch.up (Side.inr (p.down x) (p.down y))
  have hs := K.split hy.root.anch hz (p.paired (H.origin A)).rev.root.anch hy.rev.root.anch
  have hv := K.v_le hz hy.rev.root.anch hJ
  rw [Volume.gap, ← kernel_v_join, ← kernel_v_down, ← p.kernel_pair]
  refine le_trans ?_ (hv.trans ?_)
  · linarith only [hs, hy.v_eq]
  apply mul_le_mul_of_nonneg_left _ hJ.le
  apply sub_le_iff_le_add.mpr
  rw [← hy hJ]
  exact K.subadd_left hJ ..

theorem Q_shift_right (x y : H A) (t) (hJ : 0 < J) :
    P.Q x (H.shift y t) J = Real.exp (-t / J) * P.Q x y J := by
  rw [Q, Q, p.shift_right .rfl _ _ _ _ hJ, mul_div_assoc]

/-- The exponential tail bound in the projection valuation. -/
theorem tail (x y : H A) (t) (hJ : 0 < J) :
    p.volume.gap x (H.shift y t) ≤ J * (Real.exp (-t / J) * P.Q x y J) := by
  rw [← p.Q_shift_right x y t hJ]
  exact p.gap_le x _ hJ

theorem tails : p.volume.Tails := by
  intro A x y
  exact ⟨P.Q x y 1, fun t _ => by
    simpa only [one_mul, div_one, mul_comm] using p.tail x y t zero_lt_one⟩

/-- Even after accounting for the mean, exponential lower bound one. -/
theorem lower_exp (x y : H A) (hJ : 0 < J) :
    Real.exp ((p.volume.v x (.refl A) - p.volume.v y (.refl A)) / J) ≤ P.Q x y J := by
  let d := p.volume.v x (.refl A) - p.volume.v y (.refl A)
  have e : p.volume.v (H.shift y d) (.refl A) = p.volume.v x (.refl A) := by
    rw [Volume.v, Volume.shift, add_div, mul_div_cancel_left₀ _ A.dim_pos.ne']
    exact add_sub_cancel _ _
  have h := p.bound_first x (H.shift y d) hJ
  rw [e, sub_self, p.Q_shift_right _ _ _ hJ, neg_div, Real.exp_neg] at h
  rw [mul_nonneg_iff_of_pos_left hJ, sub_nonneg, le_inv_mul_iff₀ (Real.exp_pos _), mul_one] at h
  exact h

end Good
end OAI.NumberTheory.Langlands.Charts.Price
