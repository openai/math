module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.DrawEra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Sensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TidyTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Splicing for prepayment

Reflecting proof (ADS G-end). Splice the reference cones to the
fixed cut. This immediately gives an era to use for prepayment on
each angular tier.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Pr Screen WGeo

variable [Request] [Design] [Block] [Loom] [Beacon] [Tidy] [Portal] [Draw] [Dress]
variable [DrawOK] [TidyTheory]

namespace Cutting
variable {z : Dial} {p : ℝ}

/-- Sending the reference metric into the optics. -/
theorem chord (hz : Vol z) (hp : DialTier p z) :
    Sensor.Chord (Draw.plan p) (c 114) Dress.speed (Draw.reg z) := by
  have e := DrawOK.enabled hz hp
  refine ⟨e.valid, by price [], e.cold, DrawOK.plan_ext _, DrawOK.plan_q _, DrawOK.plan_u _,
    e.speed.mono (by price []), ?_⟩
  unfold Draw.reg
  rw [← DrawOK.plan_s p]
  exact (TidyTheory.fill e.toBaseDoor.openDoor).metric.mono (by price [])

variable [SensorTheory]

theorem mended (hz : Vol z) (hp : DialTier p z) :
    Sensor.Mended (Draw.plan p) Dress.speed.ν (Draw.reg z) (Draw.splice z) := by
  refine SensorTheory.mended (chord hz hp) DrawOK.cut_reg.liftsOn (fun n => ?_)
    DrawOK.cut_even (DrawOK.cut_near hz)
  rw [DrawOK.plan_p]
  exact (DrawOK.cut_reg.weaken hp.lo).hol n (Set.mem_univ n)

theorem era (hz : Vol z) (hp : DialTier p z) :
    Pulse.Era (Draw.plan p) Dress.speed.ν (Draw.reg z) (Draw.splice z) := by
  have g := mended hz hp
  exact ⟨g.start, g.plus, g.minus, rfl,
    fun _ _ _ _ hx => (g.price _ _ _ _ hx).mono (by price []),
    fun _ _ _ _ hx => g.even _ _ _ _ (subset_kThick hx),
    g.cool, g.residual, g.exact_near⟩

end Cutting

theorem makeDrawEra [SensorTheory] [Lens] [Shade] [DrawLens] : DrawEra where
  era hz hp := by
    rw [DrawLens.plan, DrawLens.front]
    exact Cutting.era hz hp

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Launch.makeDrawEra

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch
