module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Curtain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel.Complete
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Widening

Add a generic cut, as if adding its saturation. Well defined by
continuity if the panel already contains a curtain.

The rank increase is the loss in degree of that cut upon modifying
the bundle according to the panel. Over a curtain this rank increase
is exactly proportional to generic rank.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel

variable {R : Arith} {A : R.Bundle} (x : A.Panel)

private def onRat (i : {X : A.Cut // A.Rational X}) : A.Panel :=
  x.adjoin (A.sat i.1)

open Classical in
/-- Widen a panel; meaningful above a curtain. -/
public def widen : A.Cut → A.Panel :=
  if h : Dense {X | A.Rational X} then h.extend (onRat x) else fun _ => x

/-- Increment in raw degree on widening. -/
@[expose] public def cost (X : A.Cut) : ℝ :=
  rk (x.widen X) - rk x

variable {X Y : A.Cut}

private theorem d_rat (hx : A.Rational X) :
    x.form.d X = A.d X - ↑(rk (x.adjoin (A.sat X)) - rk x : ℝ) := by
  rw [hx.d_form_le_eq x.form_le, hx.d_eq, shadow_form, ← EReal.coe_sub, rk_eq, rk_eq,
    sb_adjoin, inf_comm]
  congr 1
  linarith only [R.deg_sup_add_deg_inf x.sb (A.sat X)]

private theorem rk_curtain_rat (c : R.Curtain) (hx : A.Rational X) :
    rk ((c.panel A).adjoin (A.sat X)) = rk (c.panel A) + c.mass * rk X := by
  have h := d_rat (c.panel A) hx
  rw [c.d_panel, hx.d_eq, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at h
  change _ - c.mass * rk X = _ at h
  linarith only [h]

private theorem gap_curtain_rat (c : R.Curtain) (hx : A.Rational X) (hy : A.Rational Y) :
    gap ((c.panel A).adjoin (A.sat X)) ((c.panel A).adjoin (A.sat Y)) ≤ c.mass * gap X Y := by
  have hm := hx.inf hy
  have hl : (c.panel A).adjoin (A.sat (X ⊓ Y)) ≤
      (c.panel A).adjoin (A.sat X) ⊓ (c.panel A).adjoin (A.sat Y) :=
    le_inf (sb_le_sb.mp (sup_le_sup le_rfl ((hm.sat_le_sat hx).mpr inf_le_left)))
      (sb_le_sb.mp (sup_le_sup le_rfl ((hm.sat_le_sat hy).mpr inf_le_right)))
  rw [gap, gap, rk_curtain_rat c hx]
  refine (sub_le_sub_left (rk_mono hl) _).trans_eq ?_
  rw [rk_curtain_rat c hm]
  ring

private theorem gap_rat {c : R.Curtain} (hc : c.panel A ≤ x)
    (hx : A.Rational X) (hy : A.Rational Y) :
    gap (x.adjoin (A.sat X)) (x.adjoin (A.sat Y)) ≤ c.mass * gap X Y := by
  have e (U) : x.adjoin U = x ⊔ (c.panel A).adjoin U := by
    rw [← sb_inj, sb_sup, sb_adjoin, sb_adjoin, ← sup_assoc,
      sup_eq_left.mpr (sb_le_sb.mpr hc)]
  rw [e, e (A.sat Y)]
  refine (le_add_of_nonneg_right (gap_nonneg ..)).trans
    ((gap_sup_add_gap_inf ..).trans ?_)
  rw [gap_self, zero_add]
  exact gap_curtain_rat c hx hy

variable {x}

private theorem uc (h : x.Bound) : UniformContinuous (onRat x) := by
  obtain ⟨c,hc⟩ := h
  refine (LipschitzWith.of_dist_le_mul (K := ⟨_,c.mass_nonneg⟩) fun i j => ?_).uniformContinuous
  rw [Subtype.dist_eq, dist_eq_rdist, dist_eq_rdist, rdist, rdist, mul_add]
  exact add_le_add (gap_rat x hc i.2 j.2) (gap_rat x hc j.2 i.2)

public section

namespace Bound

variable [IsDense R]

theorem widen_of_rat (h : x.Bound) (hx : A.Rational X) :
    x.widen X = x.adjoin (A.sat X) := by
  rw [widen, dite_eq_left A.dense]
  exact A.dense.extend_eq (uc h).continuous ⟨X,hx⟩

theorem d (h : x.Bound) (X : A.Cut) : x.form.d X = A.d X - ↑(x.cost X) := by
  by_cases hx : A.Rational X
  · rw [cost, h.widen_of_rat hx]
    exact d_rat x hx
  change x.bundle.form.d X = _
  rw [d_form, d_eq_bot.mpr hx, EReal.bot_sub]
  apply d_eq_bot.mpr
  exact fun h => hx (A.rational_form X |>.mp
    ((Form.rational_iff_of_le x.form_le X).mp ((x.bundle.rational_form X).mpr h)))

variable [FormComplete R]

theorem continuous_widen (h : x.Bound) : Continuous x.widen := by
  rw [widen, dite_eq_left A.dense]
  exact (A.dense.uniformContinuous_extend (uc h)).continuous

theorem continuous_cost (h : x.Bound) : Continuous x.cost :=
  (continuous_rk.comp h.continuous_widen).sub continuous_const

end Bound

variable [IsDense R] [FormComplete R]

theorem gap_widen_le {c : R.Curtain} (hc : c.panel A ≤ x) (X Y : A.Cut) :
    gap (x.widen X) (x.widen Y) ≤ c.mass * gap X Y := by
  have h := (c.bound A).mono hc
  refine A.dense.denseRange_val.induction_on₂ ?_ ?_ X Y
  · exact isClosed_le
      (continuous_gap.comp ((h.continuous_widen.comp continuous_fst).prodMk
        (h.continuous_widen.comp continuous_snd))) (continuous_const.mul continuous_gap)
  · intro i j
    rw [h.widen_of_rat i.2, h.widen_of_rat j.2]
    exact gap_rat x hc i.2 j.2

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Curtain.cost (c : R.Curtain) (X : A.Cut) :
    (c.panel A).cost X = c.mass * rk X := by
  refine A.dense.denseRange_val.induction_on X ?_ ?_
  · exact isClosed_eq (c.bound A).continuous_cost (continuous_const.mul continuous_rk)
  · intro i
    rw [Panel.cost, (c.bound A).widen_of_rat i.2, rk_curtain_rat c i.2]
    abel

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel
