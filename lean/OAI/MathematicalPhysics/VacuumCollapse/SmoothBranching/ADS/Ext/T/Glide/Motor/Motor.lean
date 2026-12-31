module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Anchor.Anchor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Board
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Sailor

/-!
# Making an annulus from orbit data

We now organize the construction of the glider geometry.
`Motor` starts **given** orbit data `Roll` as well as a Cartesian
metric. While these are zoom inputs, there are also raw fields:

* The scales, boost and orbit data have raw versions; for instance
  we use this to get the charts from the construction in `Board`.
* For use in iteration, there's also a wholly raw version. We will
  see how we can take the annulus determined here and have it again,
  with guarantees, at arbitrary stages and finer zooms.

The `Pattern` holds parameters like the standard reference pitch.
`Mark` holds choices that can vary during tuning and adjustment.
`Engine` holds the bulk of the data. `Engine.form` is our choice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Motor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Stage Quay

/-- Fixed parameters for a lane. -/
structure Pattern where
  lane : Lane
  u : Pin
  /-- Standard bound for orbit readings and plane positivity.
  We take at least one. -/
  M : ℝ
  q : J.Model
  net : Anchor.Net

/-- Choices for a particular annulus. (For private disks, pocket
offsets are dummy fields.) -/
structure Mark (R : Type) where
  p₀ : R
  pdag : R
  Rmark : R
  Lmark : R

/-- Raw belt, boost and orbit data. -/
structure Stock where
  belt : BeltR
  boost : Boost ℝ
  roll : Roll ℝ

/-- Core data. -/
structure Engine [Zoom] where
  mag : Magnitude
  g : MetricK
  boost : Boost K
  raw : Hy Stock
  U : Set (KV 2)

/-- Two versions for quiet zone width etc. -/
inductive Mode
| bare
| final
deriving DecidableEq

namespace Pattern

variable [Request] [Design] [Block]
variable (P : Pattern)

def Main := P.lane = .main

instance : Decidable P.Main := inferInstanceAs (Decidable (P.lane = .main))

def orient : ℝ := if P.Main then -1 else 1

/-- Exponents. -/
def depth : ℝ := if P.Main then 1.9 * hVal else 0

def quiet : Mode → ℝ
| .bare => 5 * hVal
| .final => if P.Main then (s 580 : ℝ) else (s 475 : ℝ)

def R {F : Type} [Field F] (m : Mark F) : F :=
  if P.Main then m.Rmark else 0.004

def L {F : Type} [Field F] (m : Mark F) : F :=
  if P.Main then m.Lmark else 0.004

end Pattern

variable [Request] [Design] [Block] [Ridge] [Loop]
variable [Board.Theory]

variable (P : Pattern)

open scoped Matrix

namespace Stock

variable (t : Stock)

def maps : Board.Maps :=
  Board.Theory.protocol.make P.u t.belt t.boost t.roll

def write (g : MetricR) (m : Mark ℝ) : Ann ℝ where
  gCart := g
  chart := (t.maps P).chart
  pitch := (t.maps P).pitch
  unchart := Function.curry (t.maps P).unchart
  gauss := Function.curry (t.maps P).gauss
  ungauss := Function.curry (t.maps P).ungauss
  p₀ := m.p₀
  wide := P.u.W
  near := t.belt.pow hVal ^ 4
  quiet := t.belt.pow (P.quiet .final)
  orient := P.orient
  a := t.belt.pow P.depth
  len := t.belt.len
  red := √3
  ut := t.boost.ut
  uz := t.boost.uz
  vz := t.boost.vz
  ℓ := t.roll.ℓ
  k p s := stack2 (t.boost.axes *ᵥ top2 (t.roll.vel p s)) (vec2 0 1)
  τ p := (t.boost.axes *ᵥ t.roll.mean p) 0
  dz p := (t.boost.axes *ᵥ t.roll.mean p) 1
  A := t.roll.A
  B := t.roll.B
  C := t.roll.C
  ρ := t.roll.ρ
  ξ := t.roll.ξ
  Φ := t.roll.Φ
  Ω := t.roll.Ω
  pdag := m.pdag
  offR := P.R m
  offL := P.L m
  door := if P.Main then t.belt.pow (s 578 : ℝ) else 0.0001

end Stock

structure Mark.Link [Zoom] (m : Mark K) (t : Hy (Mark ℝ)) : Prop where
  p₀ : Reads m.p₀ t.p₀
  pdag : Reads m.pdag t.pdag
  R : Reads m.Rmark t.Rmark
  L : Reads m.Lmark t.Lmark

namespace Engine

variable [Zoom] (e : Engine)

abbrev belt : Belt := ⟨e.mag,P.lane⟩

def roll : Roll K := Roll.shadow e.raw.roll

def pitchR : Hy (V 4 → ℝ) := (e.raw.maps P).pitch

def write (g : Hy MetricR) (m : Hy (Mark ℝ)) : Hy (Ann ℝ) :=
  e.raw.write P g m

def dummy : Ann K := Ann.shadow (e.write P (fun _ => 0) ⟨0,0,0,0⟩)

def form (k : Mode) (m : Mark K) : Ann K :=
  { e.dummy P with
    gCart := e.g
    p₀ := m.p₀
    wide := P.u.wide
    near := e.mag.h ^ 4
    quiet := e.mag.pow (P.quiet k)
    orient := K.real P.orient
    a := e.mag.pow P.depth
    len := (e.belt P).len
    red := K.real (√3)
    ut := e.boost.ut
    uz := e.boost.uz
    vz := e.boost.vz
    pdag := m.pdag
    offR := P.R m
    offL := P.L m
    door :=
      if P.Main then
        if k = .bare then e.mag.h ^ 3 else e.mag.pow (s 578 : ℝ)
      else 0.0001 }

end Engine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Motor
