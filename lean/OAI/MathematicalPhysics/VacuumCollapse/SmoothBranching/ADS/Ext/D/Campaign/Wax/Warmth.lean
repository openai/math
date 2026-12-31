module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Turn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareTreaty

/-!
# Warm gauge accuracy for starting the era

Here we describe the first gauge (before any optics correction passes).
The main density is that of the activated engine, not just the earlier
oracle.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Wax

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open T.Glide G Rotate Ultra ZoomCalc
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

abbrev Bed := K → Cloth K

variable (b : Hall K) (y : Slip)

abbrev admit := y.nextDial.Admit b.ann
abbrev width := y.f * db y.page * 100000

def wedge (x : K4) : Prop :=
  Fuzzy (1e-19 * y.nextDial.Ldiam) (b.level x) ∧
  Fuzzy (b.level x) (1.94e-6 * y.nextDial.W)

/-- Basic eligibility of a warm gauge. -/
structure Warm (z : Slip) (nom g : Bed) : Prop where
  uniform : UniformZ (width y) (Function.uncurry g)
  uniform_turn : UniformZ (width y) (Function.uncurry (turnBed g))
  symm (v x) : (g v x).IsSymm
  close (v) : Price (z.x * z.page.v 225) (g v - nom v)
  beat (a d) : Beat .entered y.time b.mz a → turnBed g (a + d) = turnBed g d
  test : Wx.Test b.ann (Wx.warm y) (turnBed g)

/-- The first warm solution. "Anchor" means the boosted
axial reference in the annulus. -/
structure Sealed (z : Slip) (nom mix : Bed) (anchor : Cloth K)
    (g : Bed) (eff side : Sky → MF) : Prop extends Warm b y z nom g where
  mix (v x) : Fuzzy (1.89e-6 * y.nextDial.W) (b.level x) ∨
    Fuzzy (b.level x) (-2.9 * y.nextDial.Hdiam) → g v x = mix v x
  near (v x) : b.level x ∈ Wx.field y →
    Price (y.f * y.page.v 233.44) (g v x - anchor x)

  main (a x) : wedge b y x → Price (y.f * y.page.v 233.9999) (eff a x)
  rim (a x) : wedge b y x → ¬ admit b y 970 x → Price (9.99 * z.year.P 2) (eff a x)
  inner (a x) : wedge b y x → ¬ admit b y 580 x → Price (9.99 * z.year.P 2) (side a x)
  outer (a x) : wedge b y x → ¬ admit b y 390 x → Price (9.99 * z.year.P 31) (side a x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Wax
