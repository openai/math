module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.GliderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Emission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick

/-!
# Ray receipt attached to emission layouts

Compatibility of the glider choices with the ray normalization.
We record:

* The phase and depth behavior in a ray probe.
* For the particular pilot coefficients giving the normalization
  guarantee, there is an arithmetic word system that encompasses
  **all** glider words at each station, with the length parameter
  preserved exactly and with the clock denominator suitable for the
  inherited time mesh.

This allows deciding the glider choices (including the sign choices
that enter separation tests) once and for all before the final wave
station is operated.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open J.Ray

/-- The normalization setup at an array of slots. -/
abbrev Kiosk.emission (k : Kiosk) : Emission where
  m := k.c.m
  weight := k.c.f
  weight_pos := k.c.y.f_pos
  b := k.c.b.toSpine
  ann := k.c.b
  center := k.center
  index := k.Stop
  p := k.locus

namespace Glider

/-- Need for healthy placement, beyond validity of chance data. -/
structure Prepared (c : Chance) : Prop where
  placed : ∃ z : Spot K, z.Placed c.b c.m c.f
  healthy {x} : |c.b.level x| ≤ c.d.Ldiam → Healthy (c.b.gCart x)

namespace LensTest
variable (f : Gateway)

def observer (i : f.Stop) (x : Emission.Test) : K4 :=
  f.c.b.unpocket (f.emission.probe i x).1

structure Tested : Prop where
  phase (j) : ∃ b t, Price 0 b ∧ Price 0 t ∧
    ∀ x ∈ f.emission.region,
      (f.g j).phase f.c 0 (observer f j.1 x) =
        b * x.1 0 + f.charge j * x.1 1 + t * x.1 3
  depth (i) {x} : x ∈ f.emission.region → ∀ p,
    (Price p (f.across i (observer f i x 2)) ↔ Price p (x.1 2))
  step (i) {x y} : x ∈ f.emission.region → y ∈ f.emission.window x →
    let d := observer f i y - observer f i x
    High (f.c.ω * 0.2003) d ∧ High (f.c.ω * 0.6001) (d 2)

end LensTest

/-- Word system for the ray initialization. -/
def Captures (k : Kiosk) (freq tone : k.Glider → K)
    (i : k.Stop) (a : K × K) : Prop :=
  ∃ W C, k.emission.Arithmetic i a W 1 C k.c.y.time.inherited⁻¹ ∧
    ∀ w, LocalWord k i w →
      ∃ n ∈ W w.len, n.freq = (w.dot tone, w.dot freq)

structure Gem [Rule] (f : Gateway) : Prop where
  valid : f.emission.Valid
  tested : LensTest.Tested f
  normalize : ∃ A, f.emission.Priced A ∧
    (∀ i, Captures f.toKiosk (fun j => (f.g j).freq) (fun j => (f.g j).tone) i (A i)) ∧
    ∀ t H, f.emission.Input A t H →
      ∃ H', Route f.emission.toScene t H H' ∧ Gift f.emission.toScene t H'

end Glider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
