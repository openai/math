module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Deck
public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Test
public import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Fair

/-!
# Warmth

The calibrated q has bounded error on comparisons near the
origin at the center, by the ribbon speed bound.

This produces points of the metric web, **including** in marked spaces.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Moment Filter
open Real (exp)
open scoped Topology

/-- Order-comparable to origin (within additive cost `b`). -/
structure Collar (X : Plate) (x : X) (b : ℝ) : Prop where
  lower : X.lift X.o (-b) ≤ x
  upper : x ≤ X.lift X.o b

namespace Collar

variable {X Y : Plate} {x : X} {b J : ℝ}
variable (h : Collar X x b) (d : Desk X Y) [d.Laws]

theorem of_le (hu : x ≤ X.lift X.o b) (hl : X.o ≤ X.lift x b) : Collar X x b :=
  ⟨by simpa [X.lift_lift, X.lift_zero] using X.mono_lift (-b) hl, hu⟩

include h

theorem fair : d.Fair x :=
  (d.fair_o.lift b).down h.upper

theorem good : d.Good x :=
  (d.good_o.lift (-b)).up (h.fair d) h.lower

theorem exp_upper (hJ : 0 < J) : d.R x Y.o J ≤ exp (b / J) := by
  apply ((d.fair_o.lift b).R_mono d.rev.fair_o hJ h.upper le_rfl).trans
  rw [Desk.R_lift_left _ hJ, d.align_o.R_eq hJ, mul_one]

theorem abs_q (hJ : 0 < J) : |d.q x Y.o J| ≤ b := by
  rw [abs_le]
  constructor
  · rw [← div_le_div_iff_of_pos_right hJ, ← Real.exp_le_exp,
      (h.good d).exp_q d.rev.good_o hJ]
    refine le_trans ?_ ((h.fair d).R_mono d.rev.fair_o hJ h.lower le_rfl)
    rw [Desk.R_lift_left _ hJ, d.align_o.R_eq hJ, mul_one]
  · rw [← div_le_div_iff_of_pos_right hJ, ← Real.exp_le_exp,
      (h.good d).exp_q d.rev.good_o hJ]
    exact h.exp_upper d hJ

include d in
theorem nonneg : 0 ≤ b := (abs_nonneg _).trans (h.abs_q d one_pos)

theorem control : d.Control (exp (2 * b)) x := by
  have hb := h.nonneg d
  refine ⟨Real.one_le_exp (by positivity), h.fair d, ?_,
    _, _, h.lower, d.align_o.lift (-b), ?_⟩
  · apply (h.exp_upper d (by norm_num)).trans
    exact le_of_eq <| congrArg _ (by ring)
  · have hh : (0 : ℝ) < 1 / 2 := by norm_num
    rw [Desk.R_lift_right _ hh, d.align_o.R_eq hh, mul_one]
    exact le_of_eq <| congrArg _ (by ring)

theorem abs_v : |d.v x| ≤ b :=
  le_of_tendsto (h.good d).q_v.abs ((eventually_gt_atTop 0).mono fun _ => h.abs_q d)

end Collar

private theorem exp_remainder (t : ℝ) :
    exp t - 1 - t ≤ exp |t| * t ^ 2 := by
  have tan : exp t - 1 ≤ exp t * t := by
    have p := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at p
    linarith
  calc
    _ ≤ (exp t - 1) * t := by linarith
    _ ≤ _ := ?_
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right tan ht
  apply le_trans (b := t ^ 2)
  · rw [sq]
    exact mul_le_mul_of_nonpos_right (by linarith [Real.add_one_le_exp t]) ht
  · exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp (abs_nonneg t))

/-- First-order estimate. -/
theorem exp_residual {J q b : ℝ} (hJ : 1 ≤ J) (h : |q| ≤ b) :
    J * (J * (exp (q / J) - 1) - q) ≤ exp b * b ^ 2 := by
  have hp : 0 < J := zero_lt_one.trans_le hJ
  calc
    _ = J ^ 2 * (exp (q / J) - 1 - q / J) := by field_simp
    _ ≤ J ^ 2 * (exp |q / J| * (q / J) ^ 2) :=
      mul_le_mul_of_nonneg_left (exp_remainder _) (sq_nonneg _)
    _ = exp |q / J| * |q| ^ 2 := by rw [sq_abs]; field_simp
    _ ≤ _ := ?_
  have habs : |q / J| ≤ b := by
    rw [abs_div, abs_of_pos hp]
    exact (div_le_self (abs_nonneg _) hJ).trans h
  exact mul_le_mul (Real.exp_le_exp.mpr habs)
    (pow_le_pow_left₀ (abs_nonneg _) h _) (sq_nonneg _) (Real.exp_pos _).le

theorem Collar.err {X Y : Plate} {x : X} {b J c : ℝ}
    (h : Collar X x b) (d : Desk X Y) [d.Laws] (hJ : 1 ≤ J)
    (hs : d.q x Y.o J ≤ d.v x + c / J) :
    d.err x Y.o J ≤ c + exp b * b ^ 2 := by
  have hp : 0 < J := zero_lt_one.trans_le hJ
  have he := exp_residual hJ (h.abs_q d hp)
  rw [(h.good d).exp_q d.rev.good_o hp] at he
  rw [Desk.err, Desk.T, Desk.v_o, add_zero]
  rw [← sub_le_iff_le_add', le_div_iff₀ hp] at hs
  linarith

namespace Print.Printer
open Stamp OAI.NumberTheory.HeckeWeil.T

variable {I : Type 1} [Nonempty I] {K τ : Type} [Field K] [CharZero K]
    {S : Setup K I} {s : Spec S} {D : Decor τ} {r : Ribbon s D} (F : Printer S D)
    [F.Ink] [F.Core] {A : Rows I} {L : Layout τ} {b J : ℝ}

omit [F.Core] in
theorem center_collar {x : Slip K A} (h : SeqClose S x (origin K _) b) :
    Collar (F.X A) (F.deck A x) b := by
  have h' := F.close_deck h
  unfold origin at h'
  rw [Ink.deck_wire] at h'
  exact .of_le h'.1 h'.2

namespace Tested

variable {F} (t : F.Tested r) {y : Slip K (D.rows A L)}
include t

omit [F.Ink] in
theorem cash {x : Slip K A}
    (hx : Near S.u x) (hy : Near S.u y)
    (gx : (F.desk A L).Good (F.deck A x))
    (gy : (F.desk A L).rev.Good (F.deck _ y)) (hJ : 0 < J) :
    (r.hand J).q J x y =
      ↑(Money.cast s.u ((F.desk A L).q (F.deck A x) (F.deck _ y) J)) := by
  rw [← Money.ruler_eq hJ, gx.exp_q gy hJ, Desk.R, ENNReal.ofReal_toReal (gx.fair.finite gy.fair hJ)]
  exact (t.Q hJ hx hy).symm

theorem cash_origin (hy : Near S.u y)
    (gy : (F.desk A L).rev.Good (F.deck _ y)) (hJ : 0 < J) :
    (r.hand J).q J (origin K _) y =
      ↑(Money.cast s.u ((F.desk A L).q (F.X A).o (F.deck _ y) J)) := by
  rw [← Ink.deck_wire]
  exact t.cash .wire hy (by unfold origin; rw [Ink.deck_wire]; exact Desk.good_o _) gy hJ

/-- Speed in any centered test against origin. -/
theorem center_speed (h : SeqClose S y (origin K _) b) (hJ : 0 < J) :
    (F.desk A L).q (F.X A).o (F.deck _ y) J ≤
      (F.desk A L).rev.v (F.deck _ y) + speed L b / J := by
  have hc := F.center_collar h
  have hb := hc.nonneg (F.desk A L).rev
  have gy := hc.good (F.desk A L).rev
  refine ge_of_tendsto (gy.q_v.add_const _) ?_
  filter_upwards [eventually_ge_atTop J] with H hH
  have p := r.center hJ hH hb h
  rw [t.cash_origin h.near_left gy hJ, t.cash_origin h.near_left gy (hJ.trans_le hH),
    ← WithBot.coe_add, ← map_add, WithBot.coe_le_coe, Money.cast_le] at p
  exact p

theorem center_err (h : SeqClose S y (origin K _) b) (hJ : 1 ≤ J) :
    (F.desk A L).err (F.X A).o (F.deck _ y) J ≤ speed L b + Real.exp b * b ^ 2 := by
  rw [← Desk.rev_err]
  exact (F.center_collar h).err _ hJ (t.center_speed h (zero_lt_one.trans_le hJ))

theorem warm : F.Warm where
  hot {A L b} {y} h :=
    ⟨(F.center_collar h).good (F.desk A L).rev, speed L b + Real.exp b * b ^ 2,
      (eventually_ge_atTop 1).mono fun _ hJ => by rw [Desk.rev_err]; exact t.center_err h hJ⟩

end Tested
end Print.Printer
end OAI.NumberTheory.BSD.RADCOM
