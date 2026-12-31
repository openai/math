module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Chart
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Calendar
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Play.Regular
import OAI.Analysis.AsymptoticField.Offset
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Passenger on the side

Transit through the post-window part of the command. Like Tip's layover,
here a single Play: its charts take the side labels through, from and back
to the identity.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace HarmonicTransfer.BufferedCylinder

open Analysis.AsymptoticField Asymptotic.Wind TwoRegionControl Set Metric
open scoped FastCol

open TwoRegionControl.Assembly (side_norm)

class HasLayover [Scale] [Params] [Signal] : Prop where
  canLayover : Return.CanLayover tBack tEnd (fun t => VJet.ceval (Signal.after t))

theorem hasLayover :
    WStep (AppointmentOK Dates DayOK SignalOK FarApart) (: HasLayover) := by
  filter_upwards
  intros
  have g := AppointmentOK.good
  let M (t) (x) := actual.f t (pSide + x)
  have large := Assembly.norm_rSide
  have near {x : AsymptoticVector3} (hx : ‖x‖ < 1) : ‖pSide + x‖ ≤ aperture :=
    (side_norm hx).trans_le (by tfast)
  have big {x : AsymptoticVector3} (hx : ‖x‖ < 1) : 1 < ‖pSide + x‖ :=
    large.trans_eq (side_norm hx).symm
  have far t {x : AsymptoticVector3} (hx : ‖x‖ < 1) : ‖M t x‖ = ‖rSide‖ :=
    (Play.shell_outer ((g.atAll t).norm _) (big hx)).trans (side_norm hx)
  have r : RegularOn (Function.uncurry M) (Icc tBack tEnd ×ˢ ball 0 1) :=
    g.regular_f.after (RegularOn.id.fst.prod ((RegularOn.const pSide).add RegularOn.id.snd))
  exact ⟨M, {
    start := by
      intro x hx
      have h : ‖tBack - Day.gate Day.h‖ < schedWidth := by
        rw [Dates.gate_mark, back_sub_reset, norm_mul, norm_ofNat_col, norm_apTime]
        tfast
      unfold M
      rw [(AppointmentOK.reached DayOK.mark h).f, AppointmentOK.outside DayOK.mark (big hx)]
    stop := by
      intro x _
      unfold M
      rw [(AppointmentOK.endPlay (t := tEnd) (.inl le_rfl)).f]
      rfl
    far t _ _ hx := far t hx
    loc t _ _ hx := (far t hx).le
    ni := r.ni
    reg _ ht := r.holdLeft ht
    jet t _ x hx := by
      have h : CJetOffset _ (Function.uncurry actual.f) (t, pSide + x) _ :=
        g.control_f.jet_out t (big hx)
      refine (h.cjet_max.comp (f := fun y ↦ (t, pSide + y))
        ((PositiveOrderJetBound.const t ?_).prod
          ((PositiveOrderJetBound.id ?_ ?_).const_add pSide))).mono ?_
      · exact mem_closedBall_self g.time_pos.le
      · exact mem_closedBall_self g.time_pos.le
      · exact closedBall_subset_closedBall (by tfast)
      · exact max_le (by tfast) ((far t hx).trans_le (by tfast))
    det t _ x _ := by
      unfold M
      rw [jacobianWithin_comp_add_left]
      exact (g.atAll t).det _
    traj x hx := {
      ni := r.ni.holdRight (mem_ball_zero_iff.mpr hx)
      deriv t ht := by
        have hr := watch.reset_back.le.trans ht.1
        rw [← SignalOK.total_eq_after hr, AppointmentOK.cmd]
        exact ((g.atAll t).ode (near hx)).hasDerivWithinAt
    }
  }⟩

end HarmonicTransfer.BufferedCylinder

end

end OAI.MathematicalPhysics.NavierStokes
