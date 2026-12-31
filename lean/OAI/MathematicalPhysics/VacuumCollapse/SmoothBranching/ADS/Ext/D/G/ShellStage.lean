module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Currency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.AxisKit

/-!
# Staging the transition waves

Associate canonical skins to an issue of the waves. We specify
both the long-band construction and the extension to all bands.
They share a roll (thus the same waves as far as pitch data are
concerned); they differ in the cut at the bottom and in the use
of the extra clock in axial reduction.

In each case, the cut is a smooth step in depth, and the shutter
allows the cut zone with a little room to spare. Shutter thresholds
have a halo, with an infinitesimal allowance in units of
the corresponding depth scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Geo T.Glide Lyre Head

variable [Zoom]

/-- Additional inputs for using all bands. -/
structure EChi where
  /-- Lamp parameter -/
  M : K
  apron : Set K4
  xi : K → K4 → KC
  lam : Set KC

namespace StageCut

variable {R : Type} [Field R]

/-- Scale for halo allowance. -/
def scale (wide : Bool) (d : Dial R) : R :=
  if wide then d.δ ^ 2 else d.W

/-- Shutter threshold. -/
def bar (wide : Bool) (d : Dial R) : R :=
  if wide then 1e-20 * d.Ldiam else 1e-8 * d.W

/-- The input to a smooth step. Equal to 0 at two times the
shutter threshold and 1 at three times that threshold
(for positive depth scale). -/
def step (wide : Bool) (d : Dial R) (level : R) : R :=
  level / bar wide d - 2

def shore (wide : Bool) (d : Dial K) (level : K) : Prop :=
  ∀ ε : ℝ, 0 < ε → bar wide d - K.real ε * scale wide d ≤ level

end StageCut

variable [Request] [Design] [Forecast]

namespace Issue

variable (i : Issue)

/-- Both skins; all bands are used iff extra inputs are supplied. -/
def skin [Flute] (e : Option EChi) : Skin i.menu where
  wide := e.isSome
  kit := let b := Flute.play i.menu i.h₀.ann i.y₀ i.h₀.mz; {
    b := b
    cut := fun x => K.smoothTransition (StageCut.step e.isSome i.d (i.h.level x))
    torque := e.elim 0 fun o h _ =>
      b.turn * o.M * (b.angle h * b.pitch) ^ 2 / 2
    unit := i.ann.pocketUnit
    tiny := mon (i.y.f * 100)
  }
  edge h := i.d.χ * (Flute.play i.menu i.h₀.ann i.y₀ i.h₀.mz).dur h
  f := i.y.f
  shutter := i.area ∩ {x | StageCut.shore e.isSome i.d (i.h.level x)}
  apron := e.elim Set.univ EChi.apron
  xi := e.elim 1 EChi.xi
  Λ := e.elim {c | Price 0 c} EChi.lam

abbrev base [Flute] : Skin i.menu := i.skin none

abbrev alter [Flute] (e : EChi) : Skin i.menu := i.skin (some e)

/-- Scale for post markers. -/
def cotton (h : Hue i.menu) : K :=
  mon (-(i.y.f * h.band.gap))

end Issue

/-- Real long-band kit. -/
def kitR [Flute] (m : Menu) (h : Hall ℝ) (y : Almanac ℝ) : Kit m ℝ where
  b := Flute.punch m h.ann y h.mz
  cut := fun x => Real.smoothTransition (StageCut.step false y.nextDial (h.level x))
  torque := 0
  unit := h.ann.pocketUnit
  tiny := (y.X ^ m.ratio) ^ (-(100 : ℝ))

def cottonR (m : Menu) (y : Almanac ℝ) (h : Hue m) : ℝ :=
  (y.X ^ m.ratio) ^ h.band.gap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
