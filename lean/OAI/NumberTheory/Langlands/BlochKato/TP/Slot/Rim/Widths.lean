module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Numbers
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Wall-cost widths

Admissibility is an open (strict) condition, holding at all high
active widths as soon as the passive contribution t hz is less than z.
When the y height is zero, the high-y requirement is unnecessary.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Rim

variable {r : Rim} {τ t : ℝ}

theorem Wide.mono (w : r.Wide τ) {σ : ℝ} (h : σ ≤ τ) : r.Wide σ :=
  ⟨h.trans_lt w.1, h.trans_lt w.2.1, w.2.2⟩

theorem Admits.wide (a : r.Admits τ t) : r.Wide τ := a.1

theorem Wide.admits (w : r.Wide τ) : r.Admits τ 0 := ⟨w, by rw [zero_mul]; exact zero_lt_one⟩

theorem Admits.mono (a : r.Admits τ t) (h : r.Good) {u : ℝ} (hu : u ≤ t) :
    r.Admits τ u :=
  ⟨a.1, (mul_le_mul_of_nonneg_right hu
    (add_nonneg (add_nonneg (div_nonneg h.hx (sub_nonneg.mpr a.1.1.le))
      (div_nonneg h.hy (sub_nonneg.mpr a.1.2.1.le))) (div_nonneg h.hz.le a.1.2.2.le))).trans_lt a.2⟩

theorem Admits.expand (a : r.Admits τ t) (h : r.Good) (ht : 0 ≤ t)
    {x y σ f : ℝ} (hx : r.x - τ ≤ x - σ) (hy : r.y - τ ≤ y - σ) :
    Admits { r with x := x, y := y, f := f } σ t := by
  have hx0 := sub_pos.mpr a.1.1
  have hy0 := sub_pos.mpr a.1.2.1
  refine ⟨⟨sub_pos.mp (hx0.trans_le hx),sub_pos.mp (hy0.trans_le hy),a.1.2.2⟩,
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ ht) a.2⟩
  exact add_le_add (add_le_add (div_le_div_of_nonneg_left h.hx hx0 hx)
    (div_le_div_of_nonneg_left h.hy hy0 hy)) le_rfl

theorem Admits.threshold (a : r.Admits τ t) (h : r.Good) (ht : 0 ≤ t)
    {σ : ℝ} (hσ : σ ≤ τ) : r.Admits σ t :=
  a.expand h ht (sub_le_sub_left hσ _) (sub_le_sub_left hσ _)

theorem Admits.passive (a : r.Admits τ t) (h : r.Good) (ht : 0 ≤ t) :
    t * r.hz < r.z := by
  have z := a.1.2.2
  rw [← div_lt_one z, mul_div_assoc]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ?_) ht) a.2
  exact add_nonneg (div_nonneg h.hx (sub_nonneg.mpr a.1.1.le))
    (div_nonneg h.hy (sub_nonneg.mpr a.1.2.1.le))

/-- Width margin sufficient for an axis of height h. -/
def bar (z hz t h : ℝ) : ℝ := (2*t*h) / (1-t*hz/z)

private theorem lt_aux {z hz t h a : ℝ} (hp : 0 < 1-t*hz/z) (ha : 0 < a)
    (hh : bar z hz t h < a) : t * (h / a) < (1-t*hz/z) / 2 := by
  rw [bar, div_lt_iff₀ hp] at hh
  rw [← mul_div_assoc, div_lt_iff₀ ha]
  linear_combination hh / 2

theorem Wide.admits_high (w : r.Wide τ) (hp : t*r.hz < r.z)
    (hx : bar r.z r.hz t r.hx < r.x - τ)
    (hy : bar r.z r.hz t r.hy < r.y - τ) :
    r.Admits τ t := by
  have hw : 0 < 1-t*r.hz/r.z := sub_pos.mpr ((div_lt_one w.2.2).mpr hp)
  refine ⟨w,?_⟩
  rw [mul_add, ← mul_div_assoc t r.hz]
  linear_combination lt_aux hw (sub_pos.mpr w.1) hx + lt_aux hw (sub_pos.mpr w.2.1) hy

@[simp] theorem bar_zero (z hz t : ℝ) : bar z hz t 0 = 0 := by simp [bar]

theorem Wide.admits_unary (w : r.Wide τ) (hp : t*r.hz < r.z)
    (hx : bar r.z r.hz t r.hx < r.x - τ) (hy : r.hy = 0) :
    r.Admits τ t :=
  w.admits_high hp hx (by rw [hy,bar_zero]; exact sub_pos.mpr w.2.1)

/-- First-order loss from active markers on the *whole* rectangle. -/
def active (r : Rim) : ℝ := r.y * r.hx + r.x * r.hy

theorem Wide.vol_eq (w : r.Wide 0) : r.vol = r.full (r.x*r.y) := by
  rw [vol, full, max_eq_left w.1.le, max_eq_left w.2.1.le, max_eq_left w.2.2.le,
    ← mul_assoc r.f]

theorem Admits.retained (a : r.Admits 0 t) :
    r.retained t = r.vol - r.loss (r.x*r.y) r.active t := by
  have hp := sub_pos.mpr a.2
  rw [sub_zero, sub_zero] at hp
  rw [Rim.retained, max_eq_left hp.le, a.1.vol_eq]
  have hx := a.1.1.ne'
  have hy := a.1.2.1.ne'
  have hz := a.1.2.2.ne'
  unfold active loss full
  field_simp
  ring

theorem retained_blank (w : r.Wide 0) (hx : r.hx = 0) (hy : r.hy = 0)
    (hp : t*r.hz ≤ r.z) :
    r.retained t = r.vol - r.basic (r.x*r.y) t := by
  have hz := w.2.2.ne'
  rw [retained, hx, hy, zero_div, zero_div, zero_add, zero_add, ← mul_div_assoc,
    max_eq_left (sub_nonneg.mpr ((div_le_one w.2.2).mpr hp)), w.vol_eq]
  unfold full basic
  field_simp

end OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Rim
