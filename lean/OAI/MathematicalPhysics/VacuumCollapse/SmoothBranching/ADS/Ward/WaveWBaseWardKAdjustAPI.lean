module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKTriple
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.KField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Flux
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field

/-!
# Changing representative

The angular corner `cornerK` identifies the full linearized Weyl tensor
of the first-order field on the disk. The metric field itself isn't
uniquely specified by the Weyl tensor (infinitesimal diffeomorphisms).
Suppose we have a second-order correction and make such a change of
representative for the first-order field. We can then adjust the
correction, without changing it where both old and new first-order
fields vanish on a neighborhood.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open Pack WAction Ext

section
variable [Zoom]

def spinFrame (x : WallOsc) (y : KV 4) : WCart.R4 K := fun i j k l =>
  2 * KC.re (TT.kPack (kGraviton x) (KESU.unstereo y) i j k l)

/-- Second-order vacuum equation (Taylor convention). -/
def vacuumPair (h j : FG.Disk K K) : Prop :=
  ∀ y ∈ kTube, dN kZ kBg j y + (1/2 : K) • d2N kZ kBg h h y = 0

end

class AdjustTheory : Prop where
  weyl [Zoom] {h x} :
    KNormal h → (∀ y ∈ kTube, dN kZ kBg h y = 0) →
    Pos x → cornerK h = Grav.kWallReal x →
    ∀ y ∈ kTube, EE.Spot.linWeyl kBg h y = kZ y • WCart.disk y (spinFrame x y)
  adjust [Zoom] {h h' j} :
    KNormal h → OddK h → InvK h → (∀ y ∈ kTube, dN kZ kBg h y = 0) →
    KNormal h' → OddK h' → InvK h' → (∀ y ∈ kTube, dN kZ kBg h' y = 0) →
    (∀ y ∈ kTube, EE.Spot.linWeyl kBg h y = EE.Spot.linWeyl kBg h' y) →
    KNormal j → EvenK j → InvK j → vacuumPair h j →
    ∃ j', KNormal j' ∧ EvenK j' ∧ InvK j' ∧ vacuumPair h' j' ∧
      ∀ y ∈ kTube, h =ᶠ[Cal.hood y] 0 → h' =ᶠ[Cal.hood y] 0 → j' y = j y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward
