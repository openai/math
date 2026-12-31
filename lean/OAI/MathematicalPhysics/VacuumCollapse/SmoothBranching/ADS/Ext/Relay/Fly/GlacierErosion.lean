module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlideTide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEvent

/-!
# Glider connector geometry near the short chords

In this region the A pencils are exactly aligned along gliders.
`Tide` states the resulting simple laws near the mouths. Here we
record the scope for those laws: not just permanently employed
pencils, but also (for instance) preliminary or cropped ones.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Stage Silo

/-- Erosion rules, including an inland variant when we know
agreement with the stationary metric further into the active side. -/
structure HighTide [Request] [Design] [Forecast] [Zoom]
    (b : Brochure) (v : K) (f : Stave K) (previous : D.Dial K → Prop) : Prop where
  tide (e) : Tide b.hall.ann b.slip.dial (f.wing e)
  floor (e) {a} : 0 < (f.wing e).chart.light a →
    0.995 * b.slip.dial.a ≤ b.hall.level ((f.wing e).chart.pos a)
  sail {x} : 0 < f.sail.flag x → 0.995 * b.slip.dial.a ≤ b.hall.level x
  inland {r : K} : 0 < r →
    (∀ x, |b.hall.level x| ≤ 2 * r → b.nom v x = b.hall.ann.gCart x) →
    ∀ {d}, previous d → ∀ e,
      let w := f.wing e
      Inland b.hall.ann r d w ∧
        ∀ a, 0 < w.chart.light a → 0 < w.shine a.1 →
          b.hall.level (w.chart.pos a) ≤ r →
          0.34 * b.slip.dial.Hdiam ≤ b.hall.level (w.chart.pos a) →
          ¬d.Admit b.hall.ann 430 (w.chart.pos a) → w.canvas a = 1
  avoids (e) {a} : 0 < (f.wing e).chart.light a →
    b.slip.dial.Admit b.hall.ann 810 ((f.wing e).chart.pos a) →
      5 * b.slip.dial.W < b.hall.level ((f.wing e).chart.pos a)

class Erosion [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
    [Rider] [Press] : Prop where
  high [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill} :
    p.OK → s.OK p → ∀ v {k i}, i ∈ Press.cells k → i.rank = 4 →
      HighTide s.b v (Press.staveK s.b.print (s.b.ledger v) k i)
        (fun d => ∃ y : Stagebill, y.OK p ∧ y.b.slip.dial = d)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly
