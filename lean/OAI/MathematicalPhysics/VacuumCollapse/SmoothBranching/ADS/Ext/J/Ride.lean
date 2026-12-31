module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Pass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareWallet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.JTrainerHours
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerRoom

/-!
# Junction mission

In the workspace period with two successive years, `y` and `z`, a
station operates at the junction selected for `y`. The junction
costs use `y.f` as basic unit. The fares use `z`, in particular with
`z.x` equal to `y.f`.

Here are integration-level conditions coming in (ADS `dstations`).
Ingress depth is 0.8 of the junction depth, with the metric placed
at high accuracy with respect to the active anchor for `y`. At exit
we want to be through to a depth small even with respect to the
reciprocal junction oscillator scale, with high accuracy with respect
to the anchor for `z` there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ride

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc D

variable [Request] [Design] [Forecast] [Zoom]

variable (r : Purse) (spotJ : K) (ga : K4 → Matrix (Fin 4) (Fin 4) K) (w : Wind r.active) (P : Plate K)

abbrev xJ := r.h.ann.x spotJ

abbrev param := r.y.year.junction

abbrev bay := mon ((param r).fy (0.32 * (param r).w))

abbrev pass := Pass.board (param r) r.z.dial.a r.y.time.coarse r.y.time.slow

structure Admission : Prop where
  storm : r.Storm (0.8 * xJ r spotJ) 0.47 17 .refinement w
  voucher : ∃ l, (pass r).Voucher r.h.ann r.z.dial.a id w l
  anchor (X : K4) : r.h.ann.level X ∈ Set.Icc (0.8 * xJ r spotJ) (bay r) →
    Price ((param r).fy ((param r).v 231.94)) (w.g 0 X - (ga X).map (algebraMap K KC))
  lee : r.Lee (0.8 * xJ r spotJ) 0.47 (r.width 76) w P
  axis : r.Axis (bay r) P
  calm : r.Calm (bay r) P

variable (w' : Wind r.active) (P' : Plate K)

abbrev front := (param r).front

abbrev exit := Pass.leave (param r) r.z.dial.a (front r)

/-- New wind and plate. Here the anchor is the one for the incoming
year. Also the spectator is now frozen. -/
structure Advance : Prop where
  storm : r.Storm (front r) 0.33 16 .merged w'
  same (X : K4) : ¬ Price ((param r).fy (0.34 * (param r).w)) (r.h.ann.level X) →
    w'.g 0 X = w.g 0 X ∧ ∀ i, w'.f 0 i X = w.f 0 i X
  voucher : ∃ l, (exit r).Voucher r.h.ann r.z.dial.a still w' l
  anchor (X : K4) : r.h.ann.level X ∈ Set.Icc 0 (10 * front r) →
    Price (r.z.year.f * r.z.year.menu.v 233.97)
      (w'.g 0 X - (ga X).map (algebraMap K KC))
  lee : r.Lee (front r) 0.33 (r.width 77) w' P'
  calm : r.Calm (4 * front r) P'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ride
