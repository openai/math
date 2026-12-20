module

public import OAI.NumberTheory.BSD.C07.Separator.Tune
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Fee
public import OAI.NumberTheory.BSD.C04.RF.Defs
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Comparing the slot budget to the cone budget

The slot degree contribution at width mass can be absorbed into the cone
estimate; and in the tuned regime both bounds (times mass for cone) are
of order lower-frequency times height squared. We keep constants uniform
even as band length goes to zero (not needed for fixed bands).
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Separator
open Trial

variable {B : Box} {d : Dial} {X D : ℝ}

/-- Lower bound on the cone cap, for billing. -/
theorem floor_le_singleFee (h : d.Good B X) (hp : 0 < D) (hx : D ≤ X) :
    B.band.lower * B.h / B.band.ell ≤ singleFee B d.a d.c D := by
  have hh := B.pos
  have hl := B.band.lower_pos
  have he := B.band.ell_pos
  have ha := d.a_pos
  have hc := d.c_pos
  have hg : 0 ≤ Real.log ((B.band.lower * d.a + d.c) / D) :=
    Real.log_nonneg ((one_le_div hp).mpr (by cash [h.horiz, B.band.upper_pos]))
  cash unfold [singleFee, coneSlack]

variable {k : ℝ}

/-- Uniform slot budget bound at width mass. -/
theorem budget_at_m (B : Box) (hk : 0 ≤ k) :
    B.budget k B.m ≤ 4 * (1 + 2*k) * B.band.lower * B.h^2 := by
  have he := B.band.ell_pos
  have hl := B.band.lower_pos
  have hh := B.pos
  have he' := B.band.ell_le
  have hg : Real.log (2 / B.band.ell) * B.band.ell ≤ 2 :=
    (le_div_iff₀ he).mp (Real.log_le_self (by positivity))
  have ha := B.band.avg_le_upper.trans (upper_le_four _)
  rw [Box.budget, ← B.m_mul_avg, Box.m]
  rw [show B.h * B.band.ell * B.band.avg *
      (B.h * B.band.ell + k * B.h * Real.log (2 / B.band.ell)) =
    (B.band.ell^2 + (Real.log (2 / B.band.ell) * B.band.ell) * k) * B.band.avg * B.h^2
    by ring]
  calc
    _ ≤ (1 + 2*k) * B.band.avg * B.h^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by cash) B.band.avg_pos.le)
        (sq_nonneg _)
    _ ≤ (1 + 2*k) * (4 * B.band.lower) * B.h^2 := by gcongr
    _ = _ := by ring

theorem budget_le_singleFee (hk : 0 ≤ k)
    (h : d.Good B X) (hp : 0 < D) (hx : D ≤ X) :
    B.budget k B.m ≤ B.m * (4 * (1 + 2*k)) * singleFee B d.a d.c D := by
  refine (budget_at_m B hk).trans ?_
  have := (div_le_iff₀ B.band.ell_pos).mp (floor_le_singleFee h hp hx)
  rw [show 4 * (1 + 2*k) * B.band.lower * B.h^2 =
      4 * (1 + 2*k) * B.h * (B.band.lower * B.h) by ring]
  exact (mul_le_mul_of_nonneg_left this
    (by cash only [hk, B.pos])).trans (by rw [Box.m]; exact le_of_eq (by ring))

/-- Growth bound for tuned cones. -/
@[expose] def growth (m : ℝ) : ℝ :=
  2 * (2*K*m^2 + (1+m^2) * (4*K*m^2))

variable {m : ℝ}

theorem growth_pos (hm : 10 ≤ m) : 0 < growth m :=
  by cash [K_pos] unfold [growth]

/-- Tuned cone budget. -/
theorem Tuned.m_mul_singleFee (H : Tuned m B d) :
    B.m * singleFee B d.a d.c (low m B) ≤ growth m * B.band.lower * B.h^2 := by
  have hl := B.band.lower_pos
  have hh := B.pos
  have he := B.band.ell_pos
  have hm := H.ten
  have hK := K_pos
  have hc' : d.c ≤ (K * m^4 * B.band.lower * B.h) / 2 := by
    have := mul_le_mul_of_nonneg_right (show 4 ≤ m^2 by cash only [hm]) (show
      0 ≤ K * m^2 * B.band.lower * B.h by positivity)
    linarith only [this, H.c.2]
  have h₁ : 1 + 2 * d.c / (B.band.lower * d.a) ≤ 2 := by
    rw [← le_sub_iff_add_le', div_le_iff₀ (mul_pos hl d.a_pos)]
    linarith only [hc', mul_le_mul_of_nonneg_left H.a.1 hl.le]
  have hx : 1 + Real.log ((B.band.lower * d.a + d.c) / low m B) ≤ 4*K*m^2 := by
    have hy := Real.log_le_sub_one_of_pos (div_pos (add_pos
      (mul_pos hl d.a_pos) d.c_pos) H.low_pos)
    rw [← le_sub_iff_add_le']
    refine hy.trans (sub_le_sub_right ?_ 1)
    rw [div_le_iff₀ H.low_pos]
    rw [low]
    linarith only [hc', d.c_pos, mul_le_mul_of_nonneg_left H.a.2 hl.le]
  have hm' : B.m ≤ B.h := by cash only [hh, B.band.ell_le] unfold [Box.m]
  have hs : B.m * (B.band.lower * B.h / B.band.ell + low m B) ≤
      (1+m^2) * B.band.lower * B.h^2 := by
    rw [mul_add]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm' H.low_pos.le)).trans ?_
    rw [Box.m, low, mul_assoc B.h, mul_div_cancel₀ _ he.ne']
    exact le_of_eq (by ring)
  rw [singleFee, coneSlack, mul_left_comm B.m, mul_add B.m, ← mul_assoc B.m]
  calc
    _ ≤ 2 * (B.h * (2*K*m^2*B.band.lower*B.h) +
        ((1+m^2) * B.band.lower * B.h^2) * (4*K*m^2)) := by
      have := d.c_pos
      have := d.a_pos
      have := B.m_pos
      have := H.low_pos
      refine mul_le_mul_of_nonneg h₁ ?_ (by positivity) (by positivity)
      exact add_le_add (mul_le_mul hm' H.c.2 d.c_pos.le hh.le)
        (mul_le_mul_of_nonneg hs hx (by positivity) (by positivity))
    _ = _ := by rw [growth]; ring

end OAI.NumberTheory.BSD.C07.Separator
