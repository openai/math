module

public import OAI.NumberTheory.Langlands.Charts.Slides
import OAI.NumberTheory.Langlands.Charts.Price.Good.Pricing

/-! # Second-order price estimates through joint enlargement -/

@[expose] public section

noncomputable section
open Filter Topology Set

namespace OAI.NumberTheory.Langlands.Charts.Price.Recovery


variable {C : Ac} [Tensor C] [Rows C] {H : Charts C} {A B : Row C}
variable {P : H.Price} (L : P.Recovery) (p : P.Good)
variable {M : ℝ → ℝ} {t J : ℝ}

def rem (x y : H A) (J : ℝ) :=
  J ^ 2 * (P.Q x y J - 1 - (L.r x - L.r y) / J)

theorem rem_nonneg (x y : H A) (hJ : 0 < J) : 0 ≤ L.rem x y J :=
  mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (le_sub_iff_add_le.mpr
    ((Real.add_one_le_exp _).trans (L.lower x y hJ))))

def guardCost (M : ℝ → ℝ) := 100 * (1 + |M 1| + |M 1|)

theorem guardCost_pos (M : ℝ → ℝ) : 0 < guardCost M := by
  unfold guardCost
  positivity

theorem rem_origin {x : H A} (hx : P.Mild M x) (hJ : 2 ≤ J) :
    L.rem x (H.origin _) J ≤ guardCost M := by
  refine (L.upper x (H.origin _) hJ).trans ?_
  unfold guardCost
  gcongr
  · exact (hx _ zero_lt_one).1.trans (le_abs_self _)
  · exact (hx _ zero_lt_one).2.trans (le_abs_self _)

theorem mild_dist {x : H A} (hx : P.Mild M x) :
    dist (L.map x) 0 ≤ guardCost M + 1 := by
  have d := le_of_tendsto (L.expansion x (H.origin _))
    ((eventually_ge_atTop 2).mono fun _ h => L.rem_origin hx h)
  rw [L.map_origin] at d
  linarith only [d, sq_nonneg (dist (L.map x) 0 - 1)]

include p in
theorem rem_pilot (h : A.Same B) (M : ℝ → ℝ) (ht : 0 ≤ t) :
    ∃ D, ∀ J, 2 ≤ J → ∀ x : H h.sum, P.Mild M x → |L.rem x (H.pilot h t) J| < D := by
  refine ⟨100 * (1 + Real.exp t * M 1 + M 1) + 1, ?_⟩
  intro J hJ x hx
  rw [abs_of_nonneg (L.rem_nonneg _ _ (by linarith))]
  refine lt_add_of_le_of_pos ((L.upper x (H.pilot h t) hJ).trans ?_) zero_lt_one
  gcongr
  · refine (slide_right (p.theoryRight.origin_pilot h ht) x zero_lt_one).trans ?_
    rw [p.Q_down _ _ _ zero_lt_one, div_one]
    exact mul_le_mul_of_nonneg_left (hx _ zero_lt_one).1 (Real.exp_pos _).le
  · exact (slide_left (p.theoryLeft.pilot_origin h ht) x zero_lt_one).trans (hx _ zero_lt_one).2

include p

private theorem rem_rectangle {x z y w : H A} (hx : P.Left.Slide x z)
    (hy : P.Right.Slide y w) (hJ : 0 < J) :
    L.rem z w J - L.rem x w J ≤ L.rem z y J - L.rem x y J := by
  unfold rem
  linear_combination J ^ 2 * p.Q_rectangle hx hy hJ

private theorem rem_down {x z : H A} (hJ : 0 < J) (t : ℝ) :
    L.rem z (H.shift (H.origin _) (-t)) J - L.rem x (H.shift (H.origin _) (-t)) J =
      Real.exp (t / J) * (L.rem z (H.origin _) J - L.rem x (H.origin _) J)
      + J * (Real.exp (t / J) - 1) * (L.r z - L.r x) := by
  unfold rem
  rw [p.Q_down _ _ _ hJ, p.Q_down _ _ _ hJ]
  field_simp
  ring

omit p in
private theorem exp_bounds (ht : 0 ≤ t) (hJ : 0 < J) (hJ' : 2 * t ≤ J) :
    Real.exp (t / J) ≤ 2 ∧ J * (Real.exp (t / J) - 1) ≤ 2 * t := by
  have h := Real.add_one_le_exp (-(t / J))
  have e := Real.exp_pos (t / J)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ e] at h
  have k : Real.exp (t / J) ≤ 2 := by
    have : t / J ≤ 1 / 2 := (div_le_iff₀ hJ).mpr (by linarith)
    linear_combination 2 * h + 2 * Real.exp (t / J) * this
  refine ⟨k, ?_⟩
  have id := div_mul_cancel₀ t hJ.ne'
  linear_combination J * h + t * k + Real.exp (t / J) * id

theorem rem_step {h : A.Same B} (ht : 0 ≤ t) (hJ : 2 ≤ J) (hJ' : 2 * t ≤ J)
    {x z : H h.sum} (hx : P.Mild M x) (hz : P.Mild M z)
    (w : P.Left.Slide x z) (k : L.r z ≤ L.r x + (2 * t + 1)⁻¹) :
    |L.rem z (H.pilot h t) J - L.rem x (H.pilot h t) J| ≤ 2 * guardCost M + 1 := by
  have pos : 0 < J := by linarith
  have e := Real.exp_pos (t / J)
  have c := guardCost_pos M
  rw [abs_le]
  constructor
  · refine le_trans ?_ (L.rem_rectangle p w (p.theoryRight.pilot_origin h ht) pos)
    linarith only [L.rem_origin hx hJ, L.rem_nonneg z (H.origin _) pos, c]
  · refine (L.rem_rectangle p w (p.theoryRight.origin_pilot h ht) pos).trans ?_
    rw [L.rem_down p pos]
    obtain ⟨ee, de⟩ := exp_bounds ht pos hJ'
    apply add_le_add
    · exact (mul_le_mul_of_nonneg_left
        ((sub_le_self _ (L.rem_nonneg x _ pos)).trans (L.rem_origin hz hJ)) e.le).trans
        (mul_le_mul_of_nonneg_right ee c.le)
    · refine (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr k) ?_).trans ?_
      · exact mul_nonneg pos.le (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
      · rw [← div_eq_mul_inv, div_le_one (by positivity)]
        linarith

theorem rem_joint {h : A.Same B} (ht : 0 ≤ t) (hJ : 2 ≤ J) (hJ' : 2 * t ≤ J)
    {x y : H h.sum} (hx : P.Mild M x) (hy : P.Mild M y)
    (w : L.Joint M (2 * t + 1)⁻¹ x y) :
    |L.rem x (H.pilot h t) J - L.rem y (H.pilot h t) J| ≤ 2 * (2 * guardCost M + 1) := by
  obtain ⟨z, hz, a, b, i, j⟩ := w
  have ha := L.rem_step p ht hJ hJ' hx hz a i
  rw [abs_sub_comm] at ha
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add ha (L.rem_step p ht hJ hJ' hy hz b j))

end OAI.NumberTheory.Langlands.Charts.Price.Recovery
