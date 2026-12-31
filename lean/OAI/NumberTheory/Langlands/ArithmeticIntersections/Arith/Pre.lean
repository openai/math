module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel.WidenOps
import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

/-!
# Pullback of panels
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel

open scoped Ac

variable {R : Arith} {A B C : R.Bundle} (f : Mor B.obj A.obj) (x y : A.Panel)

theorem pre_mono : Monotone (fun x : A.Panel => x.pre f) :=
  fun _ _ h => f.pull_mono (sb_le_sb.mpr h)

@[simp] theorem pre_top : (⊤ : A.Panel).pre f = ⊤ := sb_inj.mp (by simp)

@[simp] theorem pre_inf : (x ⊓ y).pre f = x.pre f ⊓ y.pre f :=
  sb_inj.mp (f.pull_inf ..)

theorem pre_seq (g : Mor C.obj B.obj) : x.pre (g ≫ₐ f) = (x.pre f).pre g :=
  sb_inj.mp (Mor.seq_pull ..)

theorem le_pre_iff (z : B.Panel) :
    z ≤ x.pre f ↔ z.form.Integral x.form (B.map A f) := by
  rw [← sb_le_sb, sb_pre, ← Mor.push_le_iff,
    ← B.push_shadow_le_iff z.form_le A x.form_le, shadow_form, shadow_form]

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Curtain.le_pre (c : R.Curtain) :
    c.panel B ≤ (c.panel A).pre f := by
  rw [le_pre_iff, c.form_panel_twist, c.form_panel_twist, integral_form, integral_twist_iff]
  exact B.integral_map A f

theorem gap_pre_le : gap (x.pre f) (y.pre f) ≤ gap x y := by
  rw [gap_eq x, gap, ← pre_inf, rk_eq, rk_eq, sb_pre, sb_pre, sb_inf,
    R.deg_pull, R.deg_pull, add_sub_add_left_eq_sub]
  have h := R.deg_sup_add_deg_inf y.sb (x.sb ⊓ f.range)
  rw [← inf_assoc, inf_comm y.sb x.sb] at h
  have h' : y.adjoin (x.sb ⊓ f.range) ≤ x ⊔ y := by
    rw [← sb_le_sb, sb_adjoin, sb_sup]
    exact sup_le le_sup_right (inf_le_left.trans le_sup_left)
  replace h' := rk_mono h'
  rw [rk_eq, sb_adjoin] at h'
  rw [rk_eq y]
  linarith only [h,h']

theorem dist_pre_le : dist (x.pre f) (y.pre f) ≤ dist x y := by
  rw [dist_eq_rdist, dist_eq_rdist]
  exact add_le_add (gap_pre_le f x y) (gap_pre_le f y x)

theorem continuous_pre : Continuous (fun x : A.Panel => x.pre f) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    simpa using dist_pre_le f x y).continuous

@[simp] theorem pre_aid (x : A.Panel) : x.pre (aid _) = x := sb_inj.mp (by simp)

namespace Bound

variable {x} (h : x.Bound)
include h

theorem pre : (x.pre f).Bound := by
  obtain ⟨c,hc⟩ := h
  exact (c.bound B).mono ((c.le_pre f).trans (pre_mono f hc))

variable [IsDense R] [FormComplete R]

theorem widen_pre (X : A.Cut) :
    (x.pre f).widen ((B.map A f).pull X) ≤ (x.widen X).pre f := by
  refine A.dense.denseRange_val.induction_on X ?_ ?_
  · exact isClosed_le
      ((h.pre f).continuous_widen.comp (B.map A f).continuous_pull)
      ((continuous_pre f).comp h.continuous_widen)
  · rintro ⟨X,hX⟩
    change A.Rational X at hX
    rw [(h.pre f).widen_of_rat (hX.pull B f), h.widen_of_rat hX, ← sb_le_sb, sb_adjoin, sb_pre,
      sb_pre, sb_adjoin, hX.sat_pull]
    exact sup_le (f.pull_mono le_sup_left) (f.pull_mono le_sup_right)

theorem cost_pre (X : A.Cut) :
    (x.pre f).cost ((B.map A f).pull X) ≤ x.cost X := by
  rw [(h.pre f).cost_eq le_rfl, h.cost_eq le_rfl]
  exact (gap_mono_left (h.widen_pre f X) _).trans (gap_pre_le ..)

end Bound

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel
