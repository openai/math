module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.Concert

/-!
# Posing the transition packet

Use the G roll to supply a packet sprite for the E atlas (`Maker`).
This is the interface; it also records a locator property of the
pose on positive-light patches and exact evaluation rules for its
activation pad.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide G.Head
variable [Request] [Design] [Forecast]

namespace Sprite
variable [Zoom] {b : Book} {r : Roll b.page K} (s : Sprite b r)

/-- Anchor identifies a light branch. In pocket coordinates, exact
up to a Y angle turn (no adjustment in Z); coherent under slides.
-/
structure Finds (h : G.Hue b.page) (p : K4) : Prop where
  light : (r.chart h).light (s.anchor h p) = (r.chart h).pad (b.ann.pocketChart p)
  pos : (r.chart h).pos (s.anchor h p) = b.ann.pocketChart p
  play : ∃ Y, Turn (Y / b.ann.a) ∧
    (r.spindle h).play (s.anchor h p) = p + ![0,0,0,Y]
  deck (t z) :
    let a := s.anchor h p
    s.anchor h (slide t z p) =
      (a.1 + (r.spindle h).delta ((r.spindle h).center a.1) t z, a.2)
  center (t z) : (r.spindle h).center (s.anchor h (slide t z p)).1 =
    (r.spindle h).center (s.anchor h p).1
  w (t z u) : (r.wing h).w u (s.anchor h (slide t z p)) =
    (r.wing h).w u (s.anchor h p)

structure Faithful : Prop where
  zero {h p} : (r.chart h).pad (b.ann.pocketChart p) = 0 → pad b r h p = 0
  pad_at {h p a} : (r.chart h).pos a = b.ann.pocketChart p →
    0 < (r.chart h).light a →
    pad b r h p = (r.chart h).light a * (r.wing h).shine a.1 * (r.wing h).canvas a
  finds {h p} : p ∈ b.ann.pocketBand → 0 < (r.chart h).pad (b.ann.pocketChart p) → s.Finds h p

end Sprite

abbrev program [Zoom] (i : G.Issue) := Book.openSet i.y i.h

class Fairy [Flute] : Prop where
  call [Zoom] {i : G.Issue} : i.Credible → (program i).Ready →
    ∃ s : Sprite (program i) i.roll, s.Clear ∧ s.Faithful

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place
