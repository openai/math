module
public import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Path

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Moment.Desk

open Filter
open scoped Topology

variable {X Y : Plate} {D : Desk X Y}
variable {x x' a : X} {y y' : Y} {J J' K K' : ℝ}

variable [D.Laws]

lemma Good.le_q (hx : D.Good x) (hy : D.rev.Good y) (hJ : 0 < J) :
    D.v x + D.rev.v y ≤ D.q x y J :=
  le_of_tendsto (hx.q_lim hy)
    ((eventually_ge_atTop J).mono fun _ hj => hx.q_anti hy hJ hj)

lemma Good.le_T (hx : D.Good x) (hy : D.rev.Good y) (hJ : 0 < J) :
    D.v x + D.rev.v y ≤ D.T x y J :=
  (hx.le_q hy hJ).trans (hx.q_le_T hy hJ)

lemma Good.err_nonneg (hx : D.Good x) (hy : D.rev.Good y) (hJ : 0 < J) :
    0 ≤ D.err x y J :=
  mul_nonneg hJ.le (sub_nonneg.mpr (hx.le_T hy hJ))

lemma Align.v_eq (p : D.Align x y) : D.v x + D.rev.v y = 0 :=
  tendsto_nhds_unique (p.good.T_lim p.rev.good)
    (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun _ h => (p.T_eq h).symm))

lemma Align.err_eq (p : D.Align x y) (hJ : 0 < J) : D.err x y J = 0 := by
  rw [err, p.v_eq, p.T_eq hJ, sub_zero, mul_zero]

lemma Control.abs_v_le (hx : D.Control K x) (hy : D.rev.Control K y) :
    |D.v x + D.rev.v y| ≤ 6*K :=
  le_of_tendsto (hx.good.T_lim hy.good).abs
    ((eventually_ge_atTop 2).mono fun _ => hx.abs_T_le hy)

lemma Control.abs_q_le (hx : D.Control K x) (hy : D.rev.Control K y) (hJ : 2 ≤ J) :
    |D.q x y J| ≤ 6*K :=
  abs_le.mpr
    ⟨(abs_le.mp (hx.abs_v_le hy)).1.trans (hx.good.le_q hy.good (zero_lt_two.trans_le hJ)),
      (hx.good.q_le_T hy.good (zero_lt_two.trans_le hJ)).trans (abs_le.mp (hx.abs_T_le hy hJ)).2⟩

lemma Control.err_add (hx : D.Control K x) (hy : D.rev.Control K y) (hJ : 2 ≤ J) :
    |D.err x y J - (D.err x Y.o J + D.err X.o y J)| ≤ 48*K := by
  have h := hx.abs_rect_le (D.control_o hx.one) hy (D.rev.control_o hx.one) hJ
  rw [rect, D.align_o.err_eq (zero_lt_two.trans_le hJ), add_zero,
    sub_sub, add_comm (D.err X.o y J)] at h
  exact h

lemma Control.err_le (hx : D.Control K x) (hy : D.rev.Control K y) (hJ : 2 ≤ J) :
    D.err x y J ≤ 48*K + (D.err x Y.o J + D.err X.o y J) :=
  sub_le_iff_le_add.mp (abs_le.mp (hx.err_add hy hJ)).2

lemma Align.err_le (p : D.Align x y) (hx : D.Control K x)
    (hy : D.rev.Control K y) (hJ : 2 ≤ J) : D.err x Y.o J ≤ 48*K := by
  have jp := zero_lt_two.trans_le hJ
  have h := (abs_le.mp (hx.err_add hy hJ)).1
  rw [p.err_eq jp, zero_sub, neg_le_neg_iff] at h
  exact (le_add_of_nonneg_right (D.good_o.err_nonneg p.rev.good jp)).trans h

lemma Align.gen (p : D.Align x y) : D.Gen x := by
  obtain ⟨k,hx,hy⟩ := (p.good.control.and p.rev.good.control).exists
  exact ⟨p.good, _, (eventually_ge_atTop 2).mono fun _ => p.err_le hx hy⟩

lemma gen_o (D : Desk X Y) [D.Laws] : D.Gen X.o := D.align_o.gen

lemma Gen.err_bounded (hx : D.Gen x) (hy : D.rev.Gen y) :
    ∃ C, ∀ᶠ J in atTop, D.err x y J ≤ C := by
  obtain ⟨k,hxk,hyk⟩ := (hx.toGood.control.and hy.toGood.control).exists
  obtain ⟨c,hc⟩ := hx.bounded
  obtain ⟨d,hd⟩ := hy.bounded
  refine ⟨48*k + (c+d), ?_⟩
  filter_upwards [eventually_ge_atTop 2, hc, hd] with J hJ hc hd
  rw [rev_err] at hd
  exact (hxk.err_le hyk hJ).trans (add_le_add le_rfl (add_le_add hc hd))

lemma Good.qerr_le (hx : D.Good x) (hy : D.rev.Good y) (hJ : 0 < J) :
    J * (D.q x y J - (D.v x + D.rev.v y)) ≤ D.err x y J :=
  mul_le_mul_of_nonneg_left (sub_le_sub (hx.q_le_T hy hJ) le_rfl) hJ.le

lemma Good.T_le_R_mul_q (hx : D.Good x) (hy : D.rev.Good y) (hJ : 0 < J) :
    D.T x y J ≤ D.R x y J * D.q x y J := by
  have hp := hx.R_pos hy hJ
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hp) hp.le
  rw [mul_sub, mul_one, mul_inv_cancel₀ hp.ne'] at h
  rw [T, q, mul_left_comm (D.R x y J)]
  exact mul_le_mul_of_nonneg_left h hJ.le

lemma Good.err_le (hx : D.Good x) (hy : D.rev.Good y) (hJ : 0 < J) :
    D.err x y J ≤ J * (D.q x y J - (D.v x + D.rev.v y)) + D.T x y J * D.q x y J := by
  have h := mul_le_mul_of_nonneg_left (hx.T_le_R_mul_q hy hJ) hJ.le
  rw [err,T]
  rw [T] at h
  linear_combination h

lemma Control.err_le_qerr (hx : D.Control K x) (hy : D.rev.Control K y) (hJ : 2 ≤ J) :
    D.err x y J ≤ J * (D.q x y J - (D.v x + D.rev.v y)) + (6*K)^2 := by
  refine (hx.good.err_le hy.good (zero_lt_two.trans_le hJ)).trans (add_le_add le_rfl ?_)
  apply (le_abs_self _).trans
  rw [abs_mul, sq]
  exact mul_le_mul (hx.abs_T_le hy hJ) (hx.abs_q_le hy hJ)
    (abs_nonneg _) (mul_nonneg (by norm_num) hx.pos.le)

lemma Gen.qerr_bounded (hx : D.Gen x) :
    ∃ C, ∀ᶠ J in atTop, J * (D.q x Y.o J - D.v x) ≤ C := by
  obtain ⟨c,h⟩ := hx.bounded
  refine ⟨c, ?_⟩
  filter_upwards [eventually_gt_atTop 0, h] with J hJ h
  exact le_trans (by simpa only [v_o, add_zero] using hx.toGood.qerr_le D.rev.good_o hJ) h

lemma Good.gen (hx : D.Good x) {C : ℝ}
    (h : ∀ᶠ J in atTop, J * (D.q x Y.o J - D.v x) ≤ C) : D.Gen x := by
  obtain ⟨k,hk⟩ := hx.control.exists
  refine ⟨hx, C + (6*k)^2, ?_⟩
  filter_upwards [eventually_ge_atTop 2, h] with J hJ h
  have he := hk.err_le_qerr (D.rev.control_o hk.one) hJ
  rw [v_o, add_zero] at he
  exact he.trans (add_le_add h le_rfl)

lemma Gen.lift (hx : D.Gen x) (t : ℝ) : D.Gen (X.lift x t) := by
  obtain ⟨c,h⟩ := hx.qerr_bounded
  apply (hx.toGood.lift t).gen (C := c)
  filter_upwards [eventually_gt_atTop 0, h] with J hJ h
  rwa [hx.toGood.q_lift D.rev.good_o hJ, hx.toGood.v_lift, add_sub_add_right_eq_sub]

/-- Quantitative convergence estimate used for centered comparisons. -/
lemma Good.qerr_le_of_speed (hx : D.Good x) {C : ℝ} (hJ : 0 < J)
    (h : ∀ H, J ≤ H → D.q x Y.o J ≤ D.q x Y.o H + C / J) :
    J * (D.q x Y.o J - D.v x) ≤ C := by
  have hv := ge_of_tendsto (hx.q_v.add_const (C/J))
    ((eventually_ge_atTop J).mono h)
  rwa [add_comm, ← sub_le_iff_le_add, le_div_iff₀ hJ, mul_comm] at hv

/-- Comparison with centered origin. -/
lemma control_of_bounds (D : Desk X Y) [D.Laws] {b : ℝ} (hb : 0 ≤ b)
    {x : X} (lo : X.lift X.o (-b) ≤ x) (hi : x ≤ X.lift X.o b) :
    D.Control (Real.exp (2*b)) x := by
  have he : Real.exp (b / (1/2)) = Real.exp (2*b) :=
    congrArg Real.exp (by ring)
  have hp := D.align_o.lift (-b)
  rw [neg_neg] at hp
  have hj : (0:ℝ) < 1/2 := by norm_num
  refine ⟨Real.one_le_exp (mul_nonneg zero_le_two hb), (D.fair_o.lift b).down hi, ?_,
    _, _, lo, hp, ?_⟩
  · refine ((D.fair_o.lift b).R_mono D.rev.fair_o hj hi le_rfl).trans_eq ?_
    rw [R_lift_left _ hj, D.align_o.R_eq hj, mul_one, he]
  · rw [R_lift_right _ hj, D.align_o.R_eq hj, mul_one, he]

/-- Directed exponential bound on all strikes (not just nonnegative). -/
lemma Align.rawCall_le (p : D.Align x y) (ha : D.Good a) (hJ : 0 < J) (t : ℝ) :
    D.rawCall x a t ≤ J * (Real.exp (-t/J) * D.R a y J) := by
  rw [rawCall, ← Plate.path]
  calc
    _ = D.v (X.path x a t) + D.rev.v y := by rw [← neg_eq_of_add_eq_zero_right p.v_eq]; rfl
    _ ≤ D.T (X.path x a t) y J := (p.good.path ha t).le_T p.rev.good hJ
    _ ≤ _ := by
      have h := p.left.sub_path ha.fair p.right hJ t
      rw [p.R_eq hJ, add_comm, ← sub_le_iff_le_add] at h
      exact mul_le_mul_of_nonneg_left h hJ.le

end OAI.NumberTheory.BSD.RADCOM.Moment.Desk
