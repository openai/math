module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Company
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.GuestSeedMatch

/-!
# Migrating a call

Symmetry conditions for score matching for a transition packet, in
the guest role. Compare displaced inputs: say the first location x,
displacement 0, versus location moved by (a,b), displacement
(−a,−b). The seeds then match by rotation; the same works on
including a deck transformation.

Pilot matching works even without such a restriction; for usage
on a spacetime region it suffices that the region is wide and closed
under guest movements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false

@[expose] public section

open Rotate Ultra ZoomCalc

variable [Request] [Design] [Forecast] [E.Size] [Office]

class Migration : Prop where
  seed [Zoom] {i : Issue} (hi : i.Credible) (a b : K) (star : Bool) (t z t' z' : K) :
    IntK ((a + t' - t) / (2 * K.pi)) → IntK (i.h.mz * (b + z' - z) / (2 * K.pi)) →
    GuestSeedMatch ⟨.az a b, star⟩ Set.univ false (.refl _) (Office.single i t z)
      (Office.single i t' z')
  pilot [Zoom] {i : Issue} (hi : i.Credible) (a b : K) (star : Bool) (U Y c Ω Ω') :
    let φ : Map := ⟨.az a b, star⟩
    Avg.Wide i.priceTag U → (∀ x y, x ∈ U → Office.move i x y → y ∈ U) →
    Y ⊆ Ω → Set.MapsTo (φ.lift c) Y Ω' →
    (c = 1 ∨ 0 < c ∧ ExactPrice 0 c ∧ ∀ z ∈ Y, ExactPrice 0 z.2) →
    PilotMatch φ U Y c false Ω Ω' (Office.pilot i) (Office.pilot i)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
