module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Paired chamber orientation and band geometry

Metric transition on the belt; consequences of the strict tests `Base`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl

set_option autoImplicit false
@[expose] public section
noncomputable section

open Real World Set Filter
open scoped Matrix.Norms.Elementwise
open scoped Matrix ContDiff Topology

variable {g : Fabric} {x : V 4}

theorem over_ieP (hx : OnBelt (rad (sp x))) : Over .i .f switchI x :=
  ⟨contDiff_switchI.differentiable (by simp) _,
    (eventually_beltI hx).mono (fun _ hy => (ofF_switchI hy).symm)⟩

theorem over_eiP (hx : OnBelt (radF (sp x))) : Over .f .i switchF x :=
  ⟨contDiff_switchF.differentiable (by simp) _,
    (eventually_beltF hx).mono (fun _ hy => (ofI_switchF hy).symm)⟩

theorem ge_eqP (g : Fabric) (hx : OnBelt (radF (sp x))) :
    geP g x = exp (-(2 * radClockF (sp x))) • pull (gi g (switchF x)) (jacmat switchF x) := by
  have he : scaleLog .i (switchF x) - scaleLog .f x = -radClockF (sp x) := by
    simp only [scaleLog, switchF_time, Ch.sgn]
    ring
  simpa only [he, mul_neg] using (over_eiP hx).metric g

private theorem diff_tmP : DifferentiableAt ℝ (fun u => u 0) x :=
  differentiable_apply _ _

private theorem cont_rad_spP : Continuous (fun y : V 4 => radF (sp y)) :=
  continuous_radF.comp (spCLM 3).continuous

theorem Good.temporal_eP (h : Good g) (hx : 0.126 < radF (sp x)) :
    (ori .f g x).temporal (Pi.single 0 1) := by
  rw [← rising_time, ← rising_comp diff_tmP (hasDerivAt_exp _) (exp_pos _)]
  have e : (fun y => place .f y 0) =ᶠ[𝓝 x] exp ∘ (fun y => y 0) := by
    filter_upwards [cont_rad_spP.continuousAt.eventually (eventually_gt_nhds hx)] with y hy
    exact ofF_time hy.le
  exact (rising_congr e).mp (h.rising_q _ _)

namespace Base

variable (h : Base g)
include h

theorem temporal_eP (hx : 0.112 ≤ radF (sp x)) :
    (ori .f g x).temporal (Pi.single 0 1) := by
  rcases le_or_gt (radF (sp x)) 0.14 with hu|hu
  · have hx' : OnBelt (radF (sp x)) := ⟨lt_of_lt_of_le (by norm_num) hx, hu.trans_lt (by norm_num)⟩
    have he : (fun y => y 0) = ((fun u => u 0) ∘ switch) ∘ switchF := by
      funext y
      simp only [Function.comp_apply, switch_time, radClock_switchF, switchF_time, sub_sub_cancel]
    rw [← rising_time (x := x), he, (over_eiP hx').rising
      (diff_tmP.comp _ (contDiff_switch.differentiable (by simp) _))]
    exact h.i_switch (by rwa [rad_switchF hx'])
  · exact h.good.temporal_eP (lt_trans (by norm_num) hu)

theorem sliced_eP (hx : 0.112 ≤ radF (sp x)) : Sliced (geP g x) :=
  (h.good.cone _ _).sliced (h.temporal_eP hx)

theorem ori_eP (hx : 0.112 ≤ radF (sp x)) : ori .f g x = Cone.ofSlice (geP g x) :=
  ((h.good.cone _ _).slice_eq (h.temporal_eP hx)).symm

theorem rad_eP (hx : radF (sp x) ∈ Icc 0.112 0.14) :
    Rising (Cone.ofSlice (geP g x)) x (fun y => radF (sp y)) := by
  rw [← h.ori_eP hx.1]
  have hb : OnBelt (radF (sp x)) :=
    ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2.trans_lt (by norm_num)⟩
  have he : (fun y => radF (sp y)) =ᶠ[𝓝 x] (rad ∘ sp) ∘ switchF :=
    (eventually_beltF hb).mono (fun _ hy => (rad_switchF hy).symm)
  have hu : rad (sp (switchF x)) ∈ Icc 0.112 0.14 := by rwa [rad_switchF hb]
  rw [rising_congr he, (over_eiP hb).rising ((differentiableAt_rad
    (rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hu.1))).comp _ (spCLM 3).differentiableAt)]
  rw [h.ori_i hu.2]
  exact h.rad_i hu

end Base

theorem Base.face_eP (h : Base g) (hx : 0.112 ≤ radF (sp x)) : x ∈ face .f g :=
  h.temporal_eP hx

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl
