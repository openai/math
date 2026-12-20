module
public import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Match
public import OAI.NumberTheory.HeckeWeil.AR.Busemann
import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Error
import OAI.NumberTheory.BSD.RADCOM.C02.Print.Warmth
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Stochastic

/-!
# The readout inequality

At a point on a ray with exact exponential moment calibration, consider
the desk price increment from right origin to a bounded right deck. Scaled,
this reads an increment of second-order residuals.

* Lower estimate via exponential moments for comparable targets.
  This works even as point on ray escapes at arbitrary speed.
* Upper asymptotic at fixed point via moment comparison.
* Uniform crude upper estimate at fixed point via supermodularity.

Here the right input is the **first** argument of the desk.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.HeckeWeil OAI.NumberTheory.HeckeWeil.AR
open Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.Moment.Desk

variable {X Y : Plate} (D : Desk X Y) [D.Laws]

def errInc (x : X) (y : Y) (H : ℝ) : ℝ :=
  D.err x y H - D.err X.o y H

def pulse (x : X) (y : Y) (H : ℝ) : ℝ :=
  H * (D.R X.o y H * (D.q x y H - D.q X.o y H) - D.v x)

variable {D} {x : X} {y : Y} {H : ℝ}

lemma errInc_eq (D : Desk X Y) [D.Laws] (x y H) :
    D.errInc x y H = H^2 * (D.R x y H - D.R X.o y H) - H * D.v x := by
  unfold errInc err T
  rw [D.v_o]
  ring

lemma gapPulse (hx : D.Good x) (hy : D.rev.Good y) (hH : 0 < H) :
    let d := D.q x y H - D.q X.o y H
    D.errInc x y H - D.pulse x y H =
      D.R X.o y H * (H * (H * (Real.exp (d/H) - 1) - d)) := by
  intro d
  have e : D.R x y H = D.R X.o y H * Real.exp (d/H) := by
    rw [← hx.exp_q hy hH, ← D.good_o.exp_q hy hH, ← Real.exp_add,
      ← add_div, add_sub_cancel]
  rw [errInc_eq,pulse,e]
  unfold d; ring

lemma pulse_le (hx : D.Good x) (hy : D.rev.Good y) (hH : 0 < H) :
    D.pulse x y H ≤ D.errInc x y H := by
  rw [← sub_nonneg, gapPulse hx hy hH]
  apply mul_nonneg (D.R_nonneg ..)
  apply mul_nonneg hH.le
  rw [sub_nonneg,← div_le_iff₀' hH]
  exact le_sub_iff_add_le.mpr (Real.add_one_le_exp _)

lemma le_pulse (hx : D.Good x) (hy : D.rev.Good y) (hH : 1 ≤ H)
    {b : ℝ} (hb : |D.q x y H - D.q X.o y H| ≤ b) :
    D.errInc x y H ≤ D.pulse x y H + D.R X.o y H * (Real.exp b * b^2) := by
  rw [← sub_le_iff_le_add', gapPulse hx hy (zero_lt_one.trans_le hH)]
  exact mul_le_mul_of_nonneg_left (exp_residual hH hb) (D.R_nonneg ..)

lemma pulse_upper {b : ℝ} (hx : D.Good x) (hy : D.rev.Good y) (hb : 0 ≤ b)
    (low : X.o ≤ x) (high : x ≤ X.lift X.o b) (hH : 1 ≤ H) :
    D.pulse x y H ≤ D.err x Y.o H +
      (b + Real.exp b * b^2) * D.R X.o y 1 := by
  have hp := zero_lt_one.trans_le hH
  let w := Y.o ⊔ y
  have fw : D.rev.Fair w := D.rev.fair_o.sup hy.fair
  have cross :
      D.R x y H - D.R X.o y H ≤
        D.R x Y.o H - 1 + (Real.exp (b/H)-1) * (D.R X.o w H - 1) := by
    have c₁ := hx.fair.super fw hp low (show y ≤ w from le_sup_right)
    have c₂ := (D.fair_o.lift b).super fw hp high (show Y.o ≤ w from le_sup_left)
    rw [D.R_lift_left hp,D.R_lift_left hp, D.align_o.R_eq hp] at c₂
    linarith

  have c : D.T X.o w H ≤ D.R X.o y 1 := by
    apply (D.fair_o.T_anti fw one_pos hH).trans
    have p := D.fair_o.sub_right D.rev.fair_o hy.fair one_pos
    rw [D.align_o.R_eq one_pos] at p
    unfold w T; linarith
  have d : H * (Real.exp (b/H)-1) ≤ b + Real.exp b * b^2 := by
    have e := exp_residual hH (show |b| ≤ b from (abs_of_nonneg hb).le)
    by_contra! f
    have p : 0 ≤ H * (Real.exp (b/H)-1) - b := by
      linarith [show 0 ≤ Real.exp b * b^2 by positivity]
    linarith [mul_le_mul_of_nonneg_right hH p]
  calc
    _ ≤ D.errInc x y H := pulse_le hx hy hp
    _ ≤ D.err x Y.o H + (H * (Real.exp (b/H)-1)) * D.T X.o w H := by
      rw [errInc_eq,err,T,T,v_o]
      linear_combination H^2 * cross
    _ ≤ _ := by
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left c ?_ |>.trans
        (mul_le_mul_of_nonneg_right d (D.R_nonneg ..)))
      exact mul_nonneg hp.le (sub_nonneg.mpr (Real.one_le_exp (by positivity)))

variable {Z : Type 1} [WBT Z] {pt : X → Z} (ray : Tits Z) {z : X} {t : ℝ}

lemma Match.pulse_short (m : D.Match pt) (zero : pt X.o = 0) (p : D.Align z y)
    (ht : 0 < t) (r : pt z = ray t) (hx : D.Gen x) :
    ∀ᶠ H in atTop, D.pulse x y H + t * rayPair ray (pt x) ≤
      D.err x Y.o H + AR.size (pt x) ^ 2/2 + 1 := by
  have s := (rayPair_sandwich ray (pt x) ht.le).1
  rw [← r,pair] at s
  have q := m.exact p D.align_o
  rw [zero,dist_origin] at q
  have half : (0:ℝ) < 1/2 := by norm_num
  filter_upwards [eventually_gt_atTop 0,m.upper p hx (lt_add_of_pos_right _ half),
    q.eventually (lt_mem_nhds (sub_lt_self _ half))] with H hH hi lo
  have c := pulse_le hx.toGood p.rev.good hH
  unfold errInc at c
  linarith

lemma Match.err_long (m : D.Match pt) [LawTheory Z] [StrikeAPI]
    (tight : ∀ a : Z, Tight a) (zero : pt X.o = 0) (p : D.Align z y)
    (ht : 0 < t) (r : pt z = ray t) (hx : D.Gen x) (len_x : len (pt x) = D.v x)
    (nn : 0 ≤ pt x)
    (hH : 0 < H)
    (eq : (∫ a, Real.exp (a/H) ∂(displ (ray t) 0)) = D.R X.o y H) :
    -(t * rayPair ray (pt x)) ≤ D.errInc x y H := by
  have o := (m.mgf p D.gen_o hH).1

  rw [zero] at o
  obtain ⟨int,le⟩ := m.mgf p hx hH
  have h := displ_exp_increment hH nn (tight _) (tight _) (tight _) o int
  rw [← r] at eq
  rw [eq,len_x,len_zero,dist_origin,sub_zero] at h
  have s := (rayPair_sandwich ray (pt x) ht.le).2
  rw [← r,pair] at s
  rw [errInc_eq]
  exact le_trans (by linarith only [s]) (h.trans (sub_le_sub
    (mul_le_mul_of_nonneg_left (sub_le_sub le le_rfl) (sq_nonneg _)) le_rfl))

end OAI.NumberTheory.BSD.RADCOM.Moment.Desk
