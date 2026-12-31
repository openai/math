module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Furnace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Material

/-!
# The gauge leaving the axial reduction

ADS `dann`: what we need of the raw gauge (at all passive clock offsets
and sky rotations) to cut it off, earn payments, and start final emission.
Here we record its width and symmetry, support and separation, the
earlier effective vacuum in the chamber, and incident ray data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open T.Glide Rotate Ultra ZoomCalc
open scoped Matrix

open scoped Classical ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom]

namespace Plump

/-- Width cost after the axial reduction, before any cutoff. -/
abbrev width (y : Slip) : ℝ := y.f * db y.page * c 13.55

variable (r : Purse)

def dome (X : K4) : Prop :=
  Fuzzy (1e-14 * r.z.dial.Ldiam) (r.h.level X) ∧
    Fuzzy (r.h.level X) (60 * r.z.dial.W)

def main (X : K4) : Prop :=
  dome r X ∧ r.z.dial.Admit r.h.ann 550 X

def price (X : K4) : ℝ :=
  if Fuzzy (r.h.level X) (0.42 * r.z.dial.Odiam) then 9.5 * r.z.year.P 1
  else 9.5 * r.z.year.P 2

end Plump

structure Plump (r : Purse) (o : E.Engine.Oracle) (g : Sky → MF)
    (k : K → Sky → MF) (cast : F.Fan.Cast) : Prop where
  uniform : UniformZ (Plump.width r.y) (fun z : K × Sky × K4 => k z.1 z.2.1 z.2.2)
  symm (t a X) : (k t a X).IsSymm
  real (t a X i j) : conj (k t a X i j) = k t a X i j
  beat (t a b) : Beat .entered r.y.time r.h.mz a → k t (a + b) = k t b
  turn (t) (a b : Sky) : a 2 = 0 → k t (a + b) = a.turn.pull (k t b)
  close (t a) : Price (r.z.x * r.y.page.v 233.38) (k t a - g a)
  support (t a X) : k t a X ≠ g a X →
    r.z.dial.Admit r.h.ann 610 X ∧ Fuzzy |r.h.level X| (2 * r.z.dial.Hdiam) ∧
      Fuzzy (r.h.level X) (10 * r.z.dial.W)
  vacuum (t a X) : Plump.main r X →
    Price (Plump.price r X) (o.serve .full a (k t a) X)
  clear : cast.Clear r.y r.h.ann r.h.mz r.h.lam (F.geo r.y)
  coat (i j) : cast.Coat r.y r.h.ann (F.stall r) (fun t a X => k t a X i j)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign
