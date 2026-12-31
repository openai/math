module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.RatesCalendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.Concert
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.MarkerLow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.ShellUsage

/-!
# A wharf for the transition waves

Setup for the larger transition regime (with auxiliary colors,
besides the long ones). Compare ADS dann.

* `Wharf`: choose day parameters and other raw parameters.
  Separately, choose a cold set of weather scopes for when there is
  no dependence on clocks.
* When idle: `Warms` uses warm weather; `Active` allows weather
  depending on scalloped roofs (and hence activation of new inputs).
  Otherwise, we will just use the day weather.
* `Send`: eligible inks for planting.
* `Dry`: the basic regularity condition for raw profiles.
* `Cold`: weather condition for profiles not using the clocks.

There are no decks of earlier wave packets here. These definitions
concern transition clock variables alone; they will interface to
an engine using more general profiles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra DSL D.Geo DSL.Geo Head Lyre
open scoped Matrix
open Classical

variable [Request] [Design] [Forecast] [Zoom]

abbrev Issue.Exhibit (i : Issue) := ∀ j, (i.concert.picture j).Album

structure Wharf (i : Issue) where
  e : EChi
  T : ℝ
  B : ℝ
  mask : ℝ
  limit : K
  gleam : ℝ
  idle : Bool
  cold : Set Wx.Scope
  exhibit : i.Exhibit
  step : ℝ
  fixed : Option K := none

def Issue.quayWind (i : Issue) (A : KV 3) : K × K :=
  i.drift (A 0) (A 1)

namespace Wharf
variable {i : Issue} (g : Wharf i)

abbrev w (_g : Wharf i) := i.y.f * db i.menu * c 13.55

abbrev skin [Flute] := i.alter g.e

def yard [Flute] : Yard i.menu (Fin 3) where
  skin := g.skin
  poses := Wx.venue i.y i.ann g.T g.B
  wind := i.quayWind
  limit := g.limit
  mask := g.mask
  gleam := g.gleam
  fixed := g.fixed

structure Cold (f : KV 3 × K4 → KC) : Prop where
  uniform : UniformZ g.w f
  test : Wx.Test i.ann g.cold (Function.curry f)

end Wharf

abbrev Reel [E.Size] (m : Menu) := KV 3 × Mode m K × K4 → KC

def faceUp [E.Size] {m : Menu} (f : Reel m) : Surface m (Fin 3) :=
  fun z => f (z.2.1, z.1, z.2.2)

namespace Wharf
variable {i : Issue} (g : Wharf i)

structure Dry [E.Size] (f : Reel i.menu) : Prop where
  uniform : UniformZ g.w f
  periodic : Clock.Periodic (faceUp f)

variable [Camera] [Flute]

structure Warms : Prop where
  step : g.step = 0
  idle : g.idle = true
  cold : g.cold = Wx.warm i.y

structure Active (a : i.Exhibit) (r : ℝ) : Prop where
  exhibit : g.exhibit = a
  step : g.step = r
  idle : g.idle = true
  festival : Wx.Festival i.y i.concert a
  range : Wx.Range r
  cold : g.cold = Wx.active i.y (Wx.down i.y a r)

structure Valid : Prop where
  credible : i.Credible
  festival : Wx.Festival i.y i.concert g.exhibit
  usage : i.Usage (some g.e)
  day : Wx.Day i.y g.T g.B
  limit_pos : 0 < g.limit
  limit : g.limit ≤ i.roll.limit
  growing : 1 ≺ₖ g.limit
  mask : g.mask ∈ Set.Icc 257 512
  gleam : g.gleam ≤ 0.8
  fixed : g.idle = true → g.fixed = none
  idle : g.idle = true → g.Warms ∨ ∃ a r, g.Active a r
  payout : g.idle = false → g.cold = Wx.day i.y g.T g.B

/-- Ink eligibility. -/
inductive Send (e : Leaf i.menu) : Ink (Fin 3) → Prop where
  | initial : e.initial → Send e 1
  | stamp {a r f} : g.Active a r → e.initial →
      Wx.Stamp i.y (Wx.chord i.y i.concert a e.hue) e.hue.band (K.real r) f →
      Wx.Duplicates g.yard e.hue (Wx.stampInk f) →
        Send e (Wx.stampInk f)
  | wrap {a r f} : g.Active a r → e.Valid → e.val = 23 →
      Wx.Native i.y (Wx.chord i.y i.concert a e.hue) e.hue.band (K.real r) f →
      Wx.Duplicates g.yard e.hue f →
        Send e (Wx.wrap i.roll e.hue f)

/-- A condition for inclusion from one idle space to another. -/
structure Allows (g' : Wharf i) : Prop where
  e : g'.e = g.e
  exhibit : g'.exhibit = g.exhibit
  step : g.step ≤ g'.step
  yard : g'.yard = g.yard

end Wharf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
