module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.ReturnJ
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CrossDegree
import OAI.NumberTheory.Langlands.LMS.Basic
import Mathlib.Tactic.LinearCombination

/-! # Pricing crosses by the local return pairing -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open Place

variable {R : Arith} [LMS.CompletionTheory.{0}] [LengthComplete R.G]
    {v : R.Place} (s : Specialization v) [s.Good] (A B : Row R.B)
    {X U : A.bdl.Cut} {Y V : B.bdl.Cut}

omit [LMS.CompletionTheory] [LengthComplete R.G] in
private theorem eq_some (rx : A.bdl.Rational X) : ∃ x : ℝ, A.bdl.d X = x :=
  ⟨_, (EReal.coe_toReal (A.bdl.d_ne_top _) (Bundle.d_ne_bot.mpr rx)).symm⟩

private theorem d_pt {x : ℝ} (dx : A.bdl.d X = x) (l : v.Lat A.bdl) :
    l.form.d X = ↑(x + v.weight * s.returnJ A l.pt X) := by
  rw [s.d_returnJ A, dx, EReal.coe_add]

omit [LMS.CompletionTheory] in
private theorem corners (a b c d x y u v X Y U V z r : ℝ) (hr : r ≠ 0)
    (h : x * b + a * y + u * d + c * v + r * z =
      (x + r * X) * b + a * (y + r * Y) + (u + r * U) * d + c * (v + r * V)) :
    z = X * b + a * Y + U * d + c * V := by
  apply mul_left_cancel₀ hr
  linear_combination h

private def Law (X U : A.bdl.Cut) (Y V : B.bdl.Cut) (p : v.system A) (q : v.system B) : Prop :=
  s.returnJ (A * B) (v.system.mul p q) (X.tensor V ⊔ U.tensor Y) =
    s.returnJ A p X * (Ranked.rk V - Ranked.rk Y) +
    (Ranked.rk U - Ranked.rk X) * s.returnJ B q Y +
    s.returnJ A p U * Ranked.rk Y + Ranked.rk X * s.returnJ B q V

private theorem law_pt (hX : X ≤ U) (hY : Y ≤ V)
    (rx : A.bdl.Rational X) (ry : B.bdl.Rational Y)
    (ru : A.bdl.Rational U) (rv : B.bdl.Rational V)
    (l : v.Lat A.bdl) (m : v.Lat B.bdl) : Law s A B X U Y V l.pt m.pt := by
  obtain ⟨x,dx⟩ := eq_some A rx
  obtain ⟨y,dy⟩ := eq_some B ry
  obtain ⟨u,du⟩ := eq_some A ru
  obtain ⟨w,dv⟩ := eq_some B rv
  rw [Law, Lat.mul_pt]
  have hc := d_pt s (A * B) (Bundle.d_cross_formula hX hY dx dy du dv) (l.tensor m)
  have ht := Form.d_cross_formula hX hY (d_pt s A dx l) (d_pt s B dy m)
    (d_pt s A du l) (d_pt s B dv m)
  rw [← Lat.form_tensor] at ht
  exact corners _ _ _ _ x y u w _ _ _ _ _ _ v.weight_pos.ne'
    (EReal.coe_eq_coe_iff.mp (hc.symm.trans ht))

variable [LMS.JTheory.{0}]

theorem returnJ_cross (hX : X ≤ U) (hY : Y ≤ V)
    (rx : A.bdl.Rational X) (ry : B.bdl.Rational Y)
    (ru : A.bdl.Rational U) (rv : B.bdl.Rational V)
    (p : v.system A) (q : v.system B) :
    s.returnJ (A * B) (v.system.mul p q) (X.tensor V ⊔ U.tensor Y) =
      s.returnJ A p X * (Ranked.rk V - Ranked.rk Y) +
      (Ranked.rk U - Ranked.rk X) * s.returnJ B q Y +
      s.returnJ A p U * Ranked.rk Y + Ranked.rk X * s.returnJ B q V := by
  refine ((v.denseRange_pt A).prodMap (v.denseRange_pt B)).induction_on
    (p := fun z => Law s A B X U Y V z.1 z.2) (p,q) ?_
    (fun a => law_pt s A B hX hY rx ry ru rv a.1 a.2)
  apply isClosed_eq ((s.continuous_returnJ _ _).comp (v.system.continuous_mul ..))
  apply Continuous.add
  · apply Continuous.add
    · apply Continuous.add
      · exact ((s.continuous_returnJ _ _).comp continuous_fst).mul continuous_const
      · exact continuous_const.mul ((s.continuous_returnJ _ _).comp continuous_snd)
    · exact ((s.continuous_returnJ _ _).comp continuous_fst).mul continuous_const
  · exact continuous_const.mul ((s.continuous_returnJ _ _).comp continuous_snd)

theorem returnJ_tensor (rx : A.bdl.Rational X) (ry : B.bdl.Rational Y)
    (p : v.system A) (q : v.system B) :
    s.returnJ (A * B) (v.system.mul p q) (X.tensor Y) =
      s.returnJ A p X * Ranked.rk Y + Ranked.rk X * s.returnJ B q Y := by
  simpa only [sup_idem, sub_self, mul_zero, zero_mul, zero_add] using
    s.returnJ_cross A B le_rfl le_rfl rx ry rx ry p q

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
