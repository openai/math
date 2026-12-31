module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Nest.GeoNest
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Aria
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorGift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.PencilPassage

/-!
# Launch model geometry

Conditions for the nest:

* cached fields globally regular;
* carries calibrated geometry, including the pencil;
* carries the nominal optical solution.

Through the full body (`Aria.realm`: precisely aperture −1), the body
pencil is aligned with the core pencil at dial neutral.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Nest

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc Wave Wave.Pr Launch

variable [Request] [Design] [Block] [Loom] [Dress] [Aria] [Wire] [Tor.Actual] [Nest]

class OK : Prop where
  good : model.Good
  ready : seed.Ready (-(s 895 : ℝ)) (s 895)
  booth : seed.toBooth = { Aria.booth with freq := seed.freq }
  metric : ∀ x ∈ Aria.realm, seed.g x = Aria.g x
  cloth : seed.cloth = seed.g

  time_back : ∀ x ∈ Aria.realm,
    Price 0 ((Aria.chart.pull x) 0 - x 0 / Aria.chart.lam)
  q (i : Bool) : ∀ x ∈ Aria.realm,
    seed.pen.q i x = seed.lam * Wire.pen.q i (Aria.chart.pull x)
  y (i : Bool) : ∀ x ∈ Aria.realm,
    seed.pen.y i x = Wire.pen.y i (Aria.chart.pull x)
  poised : Poised seed.toBooth seed.g (-1) (seed.slack ^ 10)
  fair : Fair seed.toBooth seed.pen (-1) (seed.slack ^ 10)
  score : ScoreP seed.toBooth seed.g seed.pen (-1) (· = 0) (· = 0)

  pact : seed.pact = Tor.Actual.pact
  opt : ∀ z ∈ seed.Band (-1), seed.seat z ∈ Aria.realm → seed.opt z = 0
  prism : Prism seed.toBooth seed.a (-1) (seed.slack ^ 10)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Nest
