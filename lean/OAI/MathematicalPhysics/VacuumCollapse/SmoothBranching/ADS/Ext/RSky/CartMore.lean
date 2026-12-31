module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSkyCart

/-!
# Polar phase price and deck laws

Additional interface for passing back to Cartesian coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Plate AxK

class CartMore : Prop where
  deck [Zoom] (z y : Pt K) : z ∈ phaseBelt → y ∈ phaseBelt → toCart z = toCart y →
    ∃ φ : K, IntK (φ/(2*K.pi)) ∧ y = (shiftZ φ z.1, z.2)
  price [Zoom] (z : Pt K) : z ∈ phaseBelt → Price 0 z.2 →
    ∀ y ∈ disc 0 z, ∀ p, Price p (y-z) → Price p (toCart y-toCart z)
  priceInv [Zoom] (a : K) (z : Pt K) : (a,z) ∈ phaseSide → Price 0 z.2 →
    ∀ y ∈ disc 0 z, ∀ p, Price p (y-z) → Price p (toPolar a y-toPolar a z)
  center [Zoom] (z : Pt K) : z ∈ phaseBelt →
    (z.1 1, toCart z) ∈ phaseSide ∧ toPolar (z.1 1) (toCart z) = z ∧
    ∀ y ∈ disc 0 (toCart z), toCart (toPolar (z.1 1) y) = y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
