module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Card
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveIngress

/-!
# The remnant at the exit to emission

Interface after the final splitting; ADS `demit`.
The wind, specialized to the zero passive clock angles, forms a usable
input for the high energy station with:

* external ledger of frequencies cleared through the fan;
* retained envelope estimates;
* choir arithmetic and beam properties.

`Ash.Tuned` relates these frequencies to the momentum substitution
used in local optical calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc E.Place
open scoped Matrix

variable [Zoom]

structure Ash (s : Studio) where
  choir : Choir
  wind : Wind s
  ink : Ledger

variable [Request] [Design] [Forecast]

/-- Length coverage on this ledger. -/
abbrev stock (c : Chance) := c.m.v 241.46

/-- Harmonic allowance per length unit. -/
abbrev toll (c : Chance) := c.m.v 241.27

def frameShelf (c : Chance) : Set K4 :=
  {X | -1e-4*c.d.Ldiam ≤ c.b.level X ∧ c.b.level X ≤ 2.01*c.d.Ldiam}

namespace Ash

variable {s : Studio} (a : Ash s) (c : Chance)

structure Good (ga : MF) : Prop where
  external : a.choir.External c
  no_voice : a.wind.f = 0
  owns : a.ink.Owns a.wind id (stock c)
  ingress {m f} : m.size ≤ stock c → a.ink m f →
    a.choir.Ingress c (m.size * toll c) (f ())
  paid (i j) : a.choir.Paid c (fun z => a.wind.metric z.1 z.2 i j)
  ga (v X) : X ∈ frameShelf c → Price (c.f*c.m.v 233) (a.wind.metric v X - ga X)

def Tuned (l : Lamp) : Prop :=
  ∀ (i : a.choir.Voice),
    let f := a.choir.front i
    ∀ {u z F v}, u ∈ c.box → f.Outer c (c.slot z u) →
      Lamp.Triad (c.b.gPocket u) F → Price 0 v →
      Price (0.3*c.db)
        (Card.pitch l c.b F / f.freq * difZ (f.phase c 0) u (F *ᵥ v) - (v 0 - v 3))

end Ash

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan
