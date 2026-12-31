module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.GRatesFares

/-!
# Short movement on earlier chords

In the chamber setup of Fares (ADS `dann`), any actual lit movement
on an earlier chord is either trivial or a leg movement. Even in
shifted charts. Thus it obeys the depth and aperture rules given there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

namespace G

open ZoomCalc Geo Campaign in
class Raised : Prop where
  rise [Request] [Design] [Forecast] [Zoom] {b y c w X Z} :
    Earlier b y c → c.Holds w → Swoop w X Z → X = Z ∨ Wx.follows c Z X

open ZoomCalc Geo Silo.Tabs in
/-- Dependence for probes, also in the presence of a scale price. -/
class Restricted : Prop where
  congr [Zoom] {B : Type} {c : Skein} (hc : c.Spun) {w : B → Wing K}
      (hw : ∀ i, c.Holds (w i)) (made : ∀ i, Echo.Made (ruling (w i)))
      {m : DSL.Move} {band} (leg : m.Legal band) (band0 : 0 ≤ band) (bh : band ≤ c.ζ / 10)
      {p} (ms : Price p m.scale) (a b : B) {f g} (hf : Lifts f) (hg : Lifts g) {x}
      (h : ∀ y, Wx.follows c x y → Price p (y-x) → f y = g y) :
    let E := Echo.rideOp (fun i => ruling (w i)) m
    E a f x = E b g x

end G

namespace Campaign.Earlier
export G.Raised (rise)
end Campaign.Earlier

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D
