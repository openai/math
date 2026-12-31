module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillClock
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthTick -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology

-- internal

/-!
# Properties of the mixed clock form

A time covector on each chart, periodically matching across the
overlap (`mix_cross`). Used to normalize rays on switching journeys.
No need for the clock to be exact.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section
noncomputable section
section
namespace Ep

open Cyl Set

variable {x : X 4}

theorem switchWeight_zero {r : ℝ} (h : r ≤ 0.75) : switchWeight r = 0 := /-impl-/ by
  unfold switchWeight
  apply Real.smoothTransition.zero_of_nonpos
  linarith

theorem switchWeight_one {r : ℝ} (h : 0.79 ≤ r) : switchWeight r = 1 := /-impl-/ by
  unfold switchWeight
  apply Real.smoothTransition.one_of_one_le
  linarith

theorem mix_inner (h : rad x ≤ 0.75) : mix .inner x = dtCov := /-impl-/ by
  simp [mix, switchWeight_zero h]

theorem mix_inner_cross (h : 0.79 ≤ rad x) : mix .inner x = jac (cross .inner) x 0 := /-impl-/ by
  simp [mix, switchWeight_one h]

theorem mix_outer (h : 0.79 ≤ r .outer x) : mix .outer x = dtCov := /-impl-/ by
  simp [mix, switchWeight_one h]

theorem mix_outer_cross (h : r .outer x ≤ 0.75) :
    mix .outer x = jac (cross .outer) x 0 := /-impl-/ by
  simp [mix, switchWeight_zero h]

theorem mix_center (s : Side) (h : rad x ≤ 0.7) : mix s x = dtCov := /-impl-/ by
  cases s
  · exact mix_inner (h.trans (by norm_num))
  · apply mix_outer
    change _ ≤ 1.5 - rad x
    linarith

theorem mix_reg (s : Side) {k : ℕ∞} (x : X 4) : CAt k (mix s) x := /-impl-/ by
  by_cases hx : 0 < rad x
  · have hj : CAt k (jac (cross s)) x := jac_reg (cross_cAt hx)
    have hj' : CAt k (fun y => jac (cross s) y 0) x :=
      (contDiffAt_pi.mp hj) 0
    have hw : CAt k (fun y => switchWeight (r s y)) x :=
      Real.smoothTransition.contDiffAt.comp x
        (contDiffAt_const.mul ((r_cAt hx).sub contDiffAt_const))
    cases s
    · exact ((contDiffAt_const.sub hw).smul contDiffAt_const).add (hw.smul hj')
    · exact ((contDiffAt_const.sub hw).smul hj').add (hw.smul contDiffAt_const)
  refine (contDiffAt_const (c := dtCov)).congr_of_eventuallyEq ?_
  have h : rad x < 0.7 := (not_lt.mp hx).trans_lt (by norm_num)
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds h)] with y hy
  exact mix_center s (le_of_lt hy)

theorem mix_periodic (s : Side) (c : ℝ) : Cyl.Periodic (mix s) c := /-impl-/ by
  intro x
  have hr : rad (x + X.cons c 0) = rad x := rad_echo .inner c x
  have hj := cross_jac_tick s c x
  cases s <;> simp only [mix, r, hr, hj]

theorem mix_cross (s : Side) (h : rad x ∈ Ioo 0 1.5) :
    (jac (cross s) x).tp.mv (mix s.other (cross s x)) = mix s x := /-impl-/ by
  have row (A : Mat 4) : A.tp.mv dtCov = A 0 := funext (A.tp.mv_axis_apply 0)
  have hd := row (jac (cross s) x)
  have hc : (jac (cross s) x).tp.mv (jac (cross s.other) (cross s x) 0) = dtCov := by
    rw [← row (jac (cross s.other) (cross s x)), ← Mat.mm_mv, ← Mat.tp_mm, cross_mm h,
      Mat.tp_one, Mat.one_mv]
  have hr := r_cross (s := s) h
  cases s
  all_goals
    simp only [mix, Side.other, r] at hc hr ⊢
    rw [hr, Mat.mv_add, Mat.mv_smul, Mat.mv_smul, hd, hc]

theorem mix_isTime {s : Side} {g : GField}
    (hg : Temporal (g x))
    (hw : 0.7 ≤ rad x → SwitchTime g s x) :
    IsTime (g x) dtCov (mix s x) := /-impl-/ by
  by_cases h : rad x < 0.7
  · rw [mix_center _ h.le]
    exact hg.isTime
  have mixPos {u v : X 4} (hu : IsTime (g x) dtCov u) (hv : IsTime (g x) dtCov v)
      (r : ℝ) :
      IsTime (g x) dtCov ((1 - switchWeight r) • u + switchWeight r • v) := by
    have ha : 0 ≤ switchWeight r := Real.smoothTransition.nonneg _
    have hb : switchWeight r ≤ 1 := Real.smoothTransition.le_one _
    have hc : Convex ℝ {y | IsTime (g x) dtCov y} :=
      convex_iff_forall_pos.mpr fun _ hy _ hz _ _ ha hb _ =>
        hg.isTime_add (IsTime.smul hy ha) (IsTime.smul hz hb)
    exact hc hu hv (sub_nonneg.mpr hb) ha (sub_add_cancel ..)
  replace hw := hw (le_of_not_gt h)
  cases s
  · exact mixPos hg.isTime hw _
  · exact mixPos hw hg.isTime _

end Ep
end

namespace Cyl

theorem Good.mix_isTime {k : ℕ∞} {g : Pair} (h : Good k g)
    (s : Side) {x} (hx : x ∈ tube 1) :
    IsTime (g s x) dtCov (Ep.mix s x) := /-impl-/ by
  exact Ep.mix_isTime (h.good s x hx).temporal
    (fun h' => h.switch s ⟨(by norm_num : (0.5 : ℝ) ≤ 0.7).trans h', hx⟩)

end Cyl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
