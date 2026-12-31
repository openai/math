module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoVoice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Seat

/-!
# The original gauge

Interface at the wave/body junction: the (as yet uncalibrated)
inner profile and lead horizontal moment at each time. In addition
to the pointwise hypotheses of stationary response we include
motions in time and by rotations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Voice

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc Wave Wave.Pr Screen

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Voice] [Seat]

class OK : Prop where
  chart_and_metric : Performance
  seat : Price (0.8 * s 800) (chart.short - Seat.t)
  foggy (t : K) : Tide.Foggy Beacon.pilot ((s 400 : ℝ) * c 140) ((s 600 : ℝ) - c 170)
    (0.4 * s 800) ((s 400 : ℝ) * c 160) (fog t) (ray t)
  fog_lift : LiftsOn (Function.uncurry fog) (Set.univ ×ˢ extAF Beacon.pilot.width)
  fog_screw (t : K) : ∀ j, IntK j →
    Set.EqOn (Tide.swirl (j * chart.angle) (fog (t + j * chart.short))) (fog t)
      (extAF Beacon.pilot.width)
  fog_hol (t : K) : ∀ x ∈ extAF Beacon.pilot.width,
    Hol (fun p : K × K => Tide.swirl p.2 (fog p.1) x)
      (disc (c 190) t ×ˢ disc (s 260) 0)
  ray_reg : RegularZ (c 190) ray Set.univ
  ray_repeat (t : K) : ∀ j, IntK j →
    ray (t + j * chart.short) ⬝ᵥ ray (t + j * chart.short) = ray t ⬝ᵥ ray t
  ray_low : ∃ t, mon ((s 600 : ℝ) + c 170) ≤ K.sqrt (ray t ⬝ᵥ ray t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Voice
