module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Batch
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Window
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Cover
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Near

/-!
# Straight tents for the high sensor batches

Nominal, unbent sensor shapes. The gain argument is responsible for bending,
fragmenting into narrow active sets and applying the activation inequality;
here we just need the bounds for a nominal tent with strictly positive slack.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real

variable (r : Radius) (b : Batch)

private def steep (r : Radius) : ℝ := 4 / r.outer

private lemma steep_pos : 0 < steep r := div_pos (by norm_num) r.outer_pos

private lemma depth_lt : b.stage.depth < steep r :=
  lt_of_le_of_lt b.stage.depth_bounds.2
    ((lt_div_iff₀ r.outer_pos).mpr (by linarith [r.outer_small]))

/-- The tent for a batch. -/
public def shape : Tent :=
  Tent.near (lt_of_lt_of_le (by norm_num) b.stage.depth_bounds.1)
    (depth_lt r b) b.scale_pos

/-- Fixed bound on the site coordinates. -/
public def bound : ℝ := 2 * steep r

public lemma bound_pos : 0 < bound r := mul_pos (by norm_num) (steep_pos r)

public lemma shape_small : (shape r b).Small (bound r) := Tent.near_small ..

variable {r b} {x : ℝ}

private lemma shape_neg (h : r.outer ≤ |log x - b.center|) :
    (shape r b).W x < 0 := by
  by_contra! hn
  have steep' : 2 * b.stage.depth < steep r * r.outer := by
    rw [steep, div_mul_cancel₀ _ r.outer_pos.ne']
    linarith [b.stage.depth_bounds.2]
  rw [← b.log_scale] at h
  exact h.not_gt (Tent.near_support _ _ _ (by linarith [r.outer_small]) steep' hn).2

public lemma shape_window (r : Radius) {hi : ℝ} (hhi : b.scale ≤ hi) :
    (shape r b).Window (b.left r) (b.right r) hi := by
  have hl : (shape r b).f (b.left r) < (shape r b).g (b.left r) :=
    Tent.near_left _ _ _ (b.left_lt_scale r)
  have hr : (shape r b).g (b.right r) < (shape r b).f (b.right r) :=
    Tent.near_right _ _ _ (b.scale_lt_right r)
  refine ⟨b.left_pos r, (b.left_lt_scale r).trans (b.scale_lt_right r), ?_, hl, ?_, ?_⟩
  · rw [← min_eq_left hl.le]
    apply shape_neg
    rw [Batch.left, log_exp]
    exact le_abs.mpr (Or.inr (by linarith))
  · rw [← min_eq_right hr.le]
    apply shape_neg
    rw [Batch.right, log_exp]
    exact le_abs.mpr (Or.inl (by linarith))
  · intro s
    refine (Tent.near_peak _ _ _ s).trans_lt (lt_of_lt_of_le ?_ hhi)
    exact mul_lt_of_lt_one_left b.scale_pos (by linarith [b.stage.depth_bounds.2])

private lemma shape_high (hx : x ∈ b.core r) :
    (3 / 4 * b.stage.depth) * x ≤ (shape r b).W x := by
  obtain ⟨hx₀, hx⟩ := Batch.mem_core.mp hx
  rw [← b.log_scale] at hx
  refine le_trans ?_ (Tent.near_reach _ _ _ hx₀ (by linarith [r.inner_small]) hx)
  refine mul_le_mul_of_nonneg_right ?_ hx₀.le
  rw [show steep r * (2 * r.inner) = 8 / 1000 by
    unfold steep Radius.inner
    have := r.outer_pos
    field_simp
    ring]
  linarith [b.stage.depth_bounds.1]

/-- Core high enough for extraction. -/
public lemma shape_high_core (hx : x ∈ b.core r) :
    1 / 100 * x ≤ (shape r b).W x :=
  le_trans (mul_le_mul_of_nonneg_right (by linarith [b.stage.depth_bounds.1])
    (Batch.mem_core.mp hx).1.le) (shape_high hx)

private lemma shape_low (hx : x ∈ b.window r) :
    (shape r b).W x + b.left r / 100 ≤ (b.stage.depth + 1 / 100) * x := by
  rw [shape, Tent.W_near]
  linarith [hx.1, mul_nonneg (steep_pos r).le (abs_nonneg (x - b.scale))]

/-- Strict slack for the low-sensor certificate. -/
public lemma shape_low_core (hx : x ∈ b.window r) :
    (shape r b).W x + b.left r / 100 ≤ 3 / 4 * x :=
  (shape_low hx).trans (mul_le_mul_of_nonneg_right (by linarith [b.stage.depth_bounds.2])
    (Batch.mem_window.mp hx).1.le)

/-- Strict slack for a certificate provided by an installed sensor at an earlier stage. -/
public lemma shape_low_boost {b₀ : Batch} (hback : b₀.stage.CanBack b.stage)
    (hx : 0 < x) {p : ℝ} (hp : 0 < p) (hxp : x * p ∈ b₀.halfCore r)
    {y : ℝ} (hy : y ∈ b.window r) (hnear : |log y - log x| ≤ r.inner / 2) :
    (shape r b).W y + b.left r / 100 ≤ (shape r b₀).W (p * y) / p := by
  have hy₀ := (Batch.mem_window.mp hy).1
  have hcore : p * y ∈ b₀.core r := by
    refine Batch.core_of_near_halfCore hxp (mul_pos hp hy₀) ?_
    rwa [mul_comm p y, log_mul hy₀.ne' hp.ne', log_mul hx.ne' hp.ne',
      add_sub_add_right_eq_sub]
  refine (shape_low hy).trans ((le_div_iff₀ hp).mpr (le_trans ?_ (shape_high hcore)))
  rw [mul_assoc, mul_comm y p]
  refine mul_le_mul_of_nonneg_right ?_ (mul_pos hp hy₀).le
  unfold Stage.CanBack at hback
  linarith [b₀.stage.depth_bounds.1]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
