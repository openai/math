module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Shaft

/-!
# Glider connectors: painted halves

The glider pieces (`Glide.Cellar`) are built from spindles with
apertures as in the interface here.

Aperture paint depends just on the depth of the launch strip point
and on affine time. Even the two wings have the same paint.

We will want the phase, line and optical behavior
from `Glide.Shaft` throughout, in particular wherever there is ink.

We'll also want sharp rates in the depth-time plane. At a strip of
the relevant color, center c, paint is sturdy under small changes
in relative depth and in time.

More criteria are tested only in actual stage conditions.
See `Lining`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc DSL Stage Silo Stave T.Glide

variable [Request] [Design] [Forecast] [Block] [Spindle]

section
variable [Zoom]

/-- Which paint we read. Lamps, movement stops, marker and margins;
plus a radial amplitude for the marker. -/
inductive Tint
  | ink | light | shine | canvas
  | hinge | plus | minus
  | flag | mark (short : Bool) | haze (short : Bool)
  | radial
  deriving DecidableEq

/-- Values on the depth-time plane. -/
abbrev Paint := Tint → K × K → K

def pair (a : Take) (c : Coord K) : K × K :=
  (level a.b.hall.ann c.1, c.2)

structure Dyed (a : Take) (P : Paint) (f : Half K) : Prop where
  ink : f.ink = P .ink ∘ pair a
  light : f.light = P .light ∘ pair a
  shine (c) : f.shine c.1 = P .shine (pair a c)
  canvas : f.canvas = P .canvas ∘ pair a
  hinge : f.hinge = P .hinge ∘ pair a
  plus : f.plus = P .plus ∘ pair a
  minus : f.minus = P .minus ∘ pair a
  flag : f.flag = P .flag ∘ pair a
  mark (i) : f.mark i = P (.mark i) ∘ pair a
  haze (i) : f.haze i = P (.haze i) ∘ pair a

structure Oiled (a : Take) (P : Paint) : Prop where
  range (i z) : P i z ∈ Set.Icc 0 1
  sturdy {x c p} : spindleGuard a 45 x c → Low p c →
    let d := 64 * a.b.slip.dialPrices.Δ
    ∀ t, |t| ≤ 4 → ∀ i, Hol (P i) (disc (p + d) x ×ˢ disc d t)

/-- Time on an angular arc with margin. -/
def Within (a : Take) (short : Bool) (v : View) : Prop :=
  (if short then gapAt a.b.hall a.b.slip.dial v.x else gap a.b.hall) -
    4 * a.b.slip.dial.Δ ≤ v.margin a.b.hall.ann

end

variable [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]
variable [Aperture] [Vista] [Bell] [Rider] [PiecerAll] [Show]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]
def Paint.rad (P : Paint) (x : K) : K := P .radial (x,0)

/-- Where even the ink lives. -/
def Framed (a : Take) (e : Bool) (z : Coord K) : Prop :=
  (frame a e z).Good a.b.hall ∧
  ∃ c, Engaged a z c ∧ spindleGuard a 44 (pair a z).1 c

/-- Criteria on the painted halves. -/
structure Illuminated (a : Take) (P : Paint) : Prop where
  bare (e v) : (a.half e v).bare = spindleBare a e v
  gear (t) : a.gear t = spindleGear a t
  gain : (drum a).gain = spindleGain a

  dyed (e v) : Dyed a P (a.half e v)
  oiled : Oiled a P
  ink (e v) {z} : 0 < (a.half e v).ink z → Framed a e z

  radial (e v short z) : (a.half e v).mark short z ≤ P.rad (pair a z).1
  within (e v short) {z} : Within a short (frame a e z) →
    (a.half e v).mark short z = P.rad (pair a z).1

  seen : Seen a
  band (v x) : a.band v x = (a.b.hall.level x * a.b.slip.dial.Δ ^ 3)^2

structure Scene (p : Province) (P : Take → Paint) : Prop where
  lit {a} : Take.Valid a p → a.role = .fly → Illuminated a (P a)
  same {a b} : Take.Valid a p → Take.Valid b p →
    a.role = .fly → a.Same b →
    ∀ {x c}, spindleGuard a 44 x c → spindleGuard b 44 x c →
      ∀ i t, P a i (x,t) = P b i (x,t)
  timing {s} : Stagebill.OK s p → ∀ k,
    Timing s.b.hall s.b.slip.dial k (Show.drum s.b.toTicket k)

end

/-- Contract to produce pieces with paint. -/
class Lining : Prop where
  scene [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} :
    p.OK → ∃ P, Scene p P
  runs [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.fly.Runs

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly
