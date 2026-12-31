module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Singular
public import OAI.NumberTheory.Langlands.BlochKato.SR.Skew

/-!
# Transverse charts

Losses are squeezed between diagonal ones at log-precision
distance quadratic in transverse displacement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Probability.Langlands

open Ink _root_.Matrix
open scoped Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Skew

def focus (s r : ℝ) (Q : Slice ι) : MainCov ι :=
  (window (ι := ι) (-s) (-r) • Q)⁻¹

def wrap (s r) (A : Mat (PairIx ι)) :=
  let W := (window (ι := ι) (-s) (-r) : Mat (PairIx ι))
  W * A * Wᴴ

lemma wrap_eq (s r) (A B C D : Mat ι) :
    wrap s r (fromBlocks A B C D) =
      fromBlocks (Real.exp s • A) (vol (s+r) • B)
        (vol (s+r) • C) (Real.exp r • D) := by
  dsimp only [wrap]
  rw [window, Cov.Frame.coe_prod, fromBlocks_conjTranspose,
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [conjTranspose_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_zero,
    Cov.coe_scaling, neg_neg, Matrix.smul_mul, Matrix.one_mul, conjTranspose_smul,
    conjTranspose_one, star_trivial, Matrix.mul_smul, Matrix.mul_one, smul_smul,
    ← Real.exp_add, vol]
  ring_nf

lemma focus_prec (s r) (Q : Slice ι) :
    (focus s r Q)⁻¹.val = wrap s r Q.val := by
  rw [focus,inv_inv]
  rfl

lemma focus_prec_eq (s r) (Q : Slice ι) :
    (focus s r Q)⁻¹.val =
      fromBlocks (Real.exp s • Q.val.toBlocks₁₁) (vol (s+r) • Q.val.toBlocks₁₂)
        (vol (s+r) • Q.val.toBlocks₂₁) (Real.exp r • Q.val.toBlocks₂₂) := by
  rw [focus_prec, ← wrap_eq, fromBlocks_toBlocks]

lemma focus_one (s r) :
    focus s r (1 : Slice ι) = rect s r := by
  suffices (focus s r (1 : Slice ι))⁻¹ = (rect s r)⁻¹ by
    rw [← inv_inv (focus s r _), this, inv_inv]
  apply Cov.Point.ext
  rw [focus_prec_eq,rect_prec,Cov.Point.val_one,← fromBlocks_one (l := ι) (m := ι)]
  simp only [toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₂₂,toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁,smul_zero]

def Pins (P Q : MainCov ι) : Prop :=
  (Q⁻¹.val.toBlocks₁₁ - P⁻¹.val.toBlocks₁₁).PosSemidef ∧
    (Q⁻¹.val.toBlocks₂₂ - P⁻¹.val.toBlocks₂₂).PosSemidef

variable {Q : Slice ι}

lemma Open.remnant_h (h : Open Q) :
    (remnant Q).toBlocks₁₁ = Q.val.toBlocks₁₁ := by
  change Q.val.toBlocks₁₁ - (2 : ℝ) • (Cov.log Q).val.toBlocks₁₁ = _
  rw [((open_iff _).mp h).1, smul_zero,sub_zero]

lemma Open.remnant_v (h : Open Q) :
    (remnant Q).toBlocks₂₂ = Q.val.toBlocks₂₂ := by
  change Q.val.toBlocks₂₂ - (2 : ℝ) • (Cov.log Q).val.toBlocks₂₂ = _
  rw [((open_iff _).mp h).2, smul_zero,sub_zero]

lemma Open.floor (h : Open Q) (s r) :
    Pins (rect s r) (focus s r Q) := by
  rw [Pins,rect_prec,focus_prec_eq, ← h.remnant_h, ← h.remnant_v]
  simp only [toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₂₂,← smul_sub]
  have p := remnant_lower Q
  rw [← fromBlocks_one (l := ι) (m := ι)] at p
  exact ⟨(p.submatrix Sum.inl).smul (Real.exp_pos s).le,
    (p.submatrix Sum.inr).smul (Real.exp_pos r).le⟩

lemma Open.roof (h : Open Q) {d} (hr : ‖Cov.log Q‖^2 ≤ d)
    (small : d ≤ 1/4) (s r) :
    Pins (focus s r Q) (rect (s+4*d) (r+4*d)) := by
  rw [Pins,rect_prec,focus_prec_eq, ← h.remnant_h, ← h.remnant_v]
  simp only [toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₂₂,Real.exp_add,← smul_smul,← smul_sub]
  have p := remnant_upper Q hr small
  rw [← fromBlocks_one (l := ι) (m := ι)] at p
  exact ⟨(p.submatrix Sum.inl).smul (Real.exp_pos s).le,
    (p.submatrix Sum.inr).smul (Real.exp_pos r).le⟩

def seated (L) (P : MainCov ι) := ((Cov.scale (-L) P).prod (1 : MainCov ι))⁻¹

lemma Pins.blocks {P Q : MainCov ι} (h : Pins P Q) (L) :
    BlockLE ixH (seated L P) (seated L Q) ∧ BlockLE ixV (seated L P) (seated L Q) := by
  simp only [BlockLE,seated,Cov.inv_prod,Cov.inv_scale,neg_neg,Cov.Point.val_prod,Cov.val_scale]
  have f {A B : Mat ι} (p : (A-B).PosSemidef) :
      (Real.exp (2*L) • A - Real.exp (2*L) • B).PosSemidef := by
    rw [← smul_sub]
    exact p.smul (Real.exp_pos _).le
  exact ⟨f h.1, f h.2⟩

end Skew

namespace Shot

open Skew

variable {R : Spectrum ι} {K : ℝ} (z : Shot R K)

lemma view_pins {P Q} (h : Pins P Q) {t : ℝ} (ht : 0 < t) :
    z.p.D.d.h.M t (z.view Q) ≤ z.p.D.d.h.M t (z.view P) ∧
    z.p.D.d.v.M t (z.view Q) ≤ z.p.D.d.v.M t (z.view P) :=
  ⟨z.p.horiz _ (h.blocks _).1 ht, z.p.vert _ (h.blocks _).2 ht⟩

lemma losses {P Q} (h : Pins P Q) :
    z.loss (z.view P) ≤ z.loss (z.view Q) ∧ z.vis (z.view P) ≤ z.vis (z.view Q) :=
  ⟨div_le_div_of_nonneg_right (sub_le_sub_left (z.view_pins h z.ht).1 _) z.Λpos.le,
    div_le_div_of_nonneg_right (sub_le_sub_left (z.view_pins h z.ht).2 _) z.Λpos.le⟩

def ob (s r) (Q : Slice ι) := z.view (focus s r Q)

lemma ob_one (s r) : z.ob s r 1 = z.ax s r := by rw [ob,focus_one,view_rect]

lemma ob_sq (s r P Q) :
    dist (z.ob s r P) (z.ob s r Q) ^ 2 = dist P Q ^ 2 / Fintype.card ι := by
  unfold ob view focus Ports.main
  rw [Ports.at_sq,Cov.dist_prod_sq,Cov.dist_scale,Cov.dist_inv,Cov.dist_smul,
    Cov.Point.dist_self, sq (0 : ℝ), zero_mul,add_zero]

lemma ob_line (s r P Q) {t} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    z.ob s r (Cov.line P Q t) = interp (z.ob s r P) (z.ob s r Q) t := by
  unfold ob view focus Ports.main
  rw [← Ports.at_line _ _ _ _ ht ht', Cov.line_prod,Cov.line_self,Cov.line_scale,
    Cov.line_inv,Cov.line_smul]
  rw [show (1-t)*(-z.L)+t*(-z.L) = -z.L by ring]

lemma ob_floor (s r) {Q} (h : Open Q) :
    z.H s ≤ z.loss (z.ob s r Q) ∧ z.V r ≤ z.vis (z.ob s r Q) := by
  rw [← z.loss_ax s r, ← z.vis_ax s r, ← z.view_rect]
  exact z.losses (h.floor ..)

lemma ob_roof (s r) {Q} (h : Open Q) {d} (hd : ‖Cov.log Q‖^2 ≤ d)
    (sm : d ≤ 1/4) :
    z.loss (z.ob s r Q) ≤ z.H (s+4*d) ∧ z.vis (z.ob s r Q) ≤ z.V (r+4*d) := by
  have := z.losses (h.roof hd sm s r)
  rw [z.view_rect,z.loss_ax,z.vis_ax] at this
  exact this

def swell (s r) (Q : Slice ι) :=
  (z.loss (z.ob s r Q) - z.H s) + (z.vis (z.ob s r Q) - z.V r)

lemma ob_reach (s r) {Q} (h : Open Q) :
    (z.reach (z.ob s r Q))^2 ≤ 32 * (z.DH s + z.DV r + z.swell s r Q) := by
  let y := z.ob s r Q
  let p := dist y (z.st y).p
  let q := dist y (z.st y).q
  have a : 0 < z.t := z.ht
  obtain ⟨u,v⟩ := z.view_pins (h.floor s r) z.ht₂
  rw [view_rect, ax, z.p.h_ax z.ht₂] at u
  rw [view_rect, ax, z.p.v_ax z.ht₂] at v
  have dp : p^2/2 ≤ 2*z.t*(z.p.H z.x (2*z.t) (z.sft s) - (z.st y).h) :=
    (half_double _ z.ht y).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right u _) (by positivity))
  have dq : q^2/2 ≤ 2*z.t*(z.p.V z.x (2*z.t) (z.sft r) - (z.st y).v) :=
    (half_double _ z.ht y).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right v _) (by positivity))
  rw [reach, div_pow, Real.sq_sqrt z.τpos.le, div_le_iff₀ z.τpos]
  unfold DH DV swell loss vis H V h₀ v₀ τ
  simp only [← sub_div, ← add_div]
  rw [← mul_div_assoc, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ z.Λpos.ne']
  change (2*(p+q))^2 ≤ _
  linear_combination 16 * dp + 16 * dq + 4 * sq_nonneg (p-q)

lemma swell_nonneg (s r) {Q} (h : Open Q) :
    0 ≤ z.swell s r Q :=
  add_nonneg (sub_nonneg.mpr (z.ob_floor s r h).1) (sub_nonneg.mpr (z.ob_floor s r h).2)

lemma swell_one (s r) : z.swell s r 1 = 0 := by simp [swell, ob_one, loss_ax, vis_ax]

def Mild (s r R₂ B : ℝ) : Prop :=
  ∀ Q, Open Q → ‖Cov.log Q‖ ^ 2 ≤ R₂ → z.swell s r Q ≤ B * ‖Cov.log Q‖ ^ 2

end Shot

namespace Study

open Filter Skew
open scoped Topology

variable [Nonempty ι] {R : Spectrum ι} (S : Study R) {s r : ℝ}

private lemma bend_bound {f : ℝ → ℝ} (h : ConvexOn ℝ Set.univ f)
    {d e B} (he : 0 < e) (hb : (f (s+4*e) - f s)/e ≤ B) (hd : 0 ≤ d) (hde : d ≤ e) :
    f (s+4*d) - f s ≤ B*d := by
  have v := h.2 (Set.mem_univ s) (Set.mem_univ (s+4*e))
    (sub_nonneg.mpr ((div_le_one he).mpr hde)) (div_nonneg hd he.le) (sub_add_cancel 1 (d/e))
  simp only [smul_eq_mul] at v
  rw [show (1-d/e)*s + d/e*(s+4*e) = s+4*d by field_simp; ring] at v
  linear_combination v + d * hb

theorem mild (hs : s < 0) (hr : r < 0) :
    ∃ e B : ℝ, 0 < e ∧ 0 ≤ B ∧ ∀ᶠ n in S.l, (S.z n).Mild s r e B := by
  let e := min 1 (min (-s) (-r)) / 8
  have se : s+4*e < 0 := by unfold e; grind
  have re : r+4*e < 0 := by unfold e; grind
  have sm : e ≤ 1/4 := by unfold e; grind
  have he : 0 < e := by unfold e; grind
  obtain ⟨B,b,bh,bv⟩ := show ∃ B : ℝ, 0 < B ∧ (S.H (s+4*e) - S.H s)/e < B ∧
      (S.V (r+4*e) - S.V r)/e < B by
    simp_rw [← max_lt_iff]
    exact exists_gt _
  have vl x (hx : x < 0) : Tendsto (fun n => (S.z n).V x) S.l (𝓝 (S.V x)) :=
    S.v_slide hx tendsto_const_nhds
  refine ⟨e, 2*B, he, by positivity, ?_⟩
  filter_upwards [(((S.h_limit se).sub (S.h_limit hs)).div_const e).eventually_le_const bh,
    (((vl _ re).sub (vl _ hr)).div_const e).eventually_le_const bv] with n u v
  let z := S.z n
  intro Q h hd
  have cv : ConvexOn ℝ Set.univ z.V := by rw [z.V_eq]; exact z.flip.convex_H
  have a := bend_bound z.convex_H he u (sq_nonneg _) hd
  have b := bend_bound cv he v (sq_nonneg _) hd
  obtain ⟨w,x⟩ := z.ob_roof s r h le_rfl (hd.trans sm)
  unfold Shot.swell
  linear_combination a + b + w + x

end Study
end OAI.NumberTheory.Langlands.BlochKato.SR
