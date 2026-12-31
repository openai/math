module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Motion

/-!
# Looking into cells of a calendar

Vocabulary for the geometry of an activation. Given a seat point d
(sky, clock, spacetime), look from Penrose coordinates q at that spacetime
point through a particular cell c.

* `screen c q` is the spacetime point.
* The pocket point is `port` q (in that cell); `booth c d q` also takes
  into account the sky.
* `rowSeats`: within a window on which we'll perform a secular inversion.
  In particular q is within the aperture (`Stalls`).
* `Point` specifies a view; `Track` specifies a weather pose throughout
  a view. Such a pose includes a controlled beat (yawAdjusted clock);
  this is useful when near a calendared pulse.
* `patron`: moving the spacetime point of a seat, not changing the
  raw pulse clock.

For ADS dann; see also `Aurora.Jar`, `Place.Material`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

variable [Request] [Design] [Forecast] [Zoom]

namespace Place.Atlas

variable {b : Book} (a : Atlas b) (c : a.Cell)

def screen (q : KV 4) : KV 4 := b.ann.pocketChart ((a.lensAt c).port q)

def Stalls : Set (KV 4) :=
  {q ∈ Glass.patch | b.Shutter ((a.lensAt c).port q)}

def Seats : Set (KV 4) :=
  {q ∈ a.Stalls c | q 3 ≺ₖ a.stretch ∧ q 2 ≺ₖ a.stretch ^ 2}

def rowSeats (r : Ray b.page) : Set (KV 4) :=
  {q ∈ a.Seats c | High 0 (a.intercept c r q)}

end Place.Atlas

namespace Engine.Aurora
open Place
variable {b : Book}

namespace Widths

def gauge (w : Widths) (b : Book) : G.Wx.Gauge :=
  ⟨w.time, w.pass, b.d + w.x, w.axial⟩

/-- Weather scope over the whole field zone. -/
def scope (w : Widths) (b : Book) : G.Wx.Scope :=
  G.Wx.scope b.yr (w.gauge b) {p | p 2 ∈ G.Wx.field b.yr}

/-- Ranges for widths including a beat width u. -/
structure Moderate (w : Widths) (b : Book) (u : ℝ) : Prop where
  x : w.x ∈ Set.Icc (b.f / b.page.v 242.22) (0.2*b.d)
  time : w.time ∈ Set.Icc 0 (0.2*b.d)
  beat : u ∈ Set.Icc b.blank (0.2*b.d)

end Widths

namespace Jar

variable (j : Jar b) (c : j.a.Cell)

def patron (d : SeatPoint) (q : KV 4) : SeatPoint :=
  (d.1, d.2.1, j.a.screen c q)

def booth (d : SeatPoint) (q : KV 4) : KV 4 :=
  b.fly d.1 ((j.a.lensAt c).port q)

structure Point (d : SeatPoint) (q : KV 4) : Prop where
  stalls : q ∈ j.a.Stalls c
  screen : j.a.screen c q = d.2.2

/-- A weather pose lifted to pre-sky Penrose coordinates,
with controlled beat. -/
structure Track (w : Widths) (u : ℝ) (c : j.a.Cell) (d : K → SeatPoint)
    (q : K → KV 4) : Prop where
  point {t} : t ∈ delta → j.Point c (d t) (q t)
  arc : Arc q
  probe : G.Wx.Probe b.ann (w.scope b) (Prod.fst ∘ d) ((j.a.lensAt c).port ∘ q)
  beat : Arc (j.beat ∘ d)
  width : Set.MapsTo (j.beat ∘ d) delta (disc u (j.beat (d 0)))

end Jar
end Engine.Aurora

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
