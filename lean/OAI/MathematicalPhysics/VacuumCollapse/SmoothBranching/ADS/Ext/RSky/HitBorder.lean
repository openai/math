module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Wave.Seam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.ConsoleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.ConsoleMemento
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Horizon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.HitWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenHealthy

/-!
# Handoff at the optical band

Credentials received from the renewals suffice for the legacy
conversion, letting us safely **issue** the optical amendments.
`Border` concerns the reference graph in our chart and its symmetry.
`Bridge` concerns

* the offer across (and above) the fresh strip with its specific
  periods and aperture arcs;
* inheritance of an older cap condition from that same legacy;
* and actually making the deposit and refreshed markings after the
  new release.

There is also a free jet offer for starting up in the first year,
conditional on comparison with the broad stationary legacy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc G Harbor Set
open scoped FastInstances

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]
variable [Morn] [Shed] [Legacy]

namespace Wave
variable [Zoom] (a : Wave) (h : Hall K) (H : Plate.Family K)

structure Border : Prop where
  offered : a.Offered (a.graph H)
  lit : (∀ v z, Tier h 0.11 z → Plate.AxialAt (H v) z) →
    a.LitAxis (a.graph H) ∧ a.Aura H 0
  axis {C r} :
    a.Clear C r (a.w 240) 0 → a.Aura H C → a.OnAxis (a.graph H) C

def morning : Prop :=
  ∀ x ∈ a.p.bay, AxK.srad x ≤ 3.2 → Healthy (a.p.shed x)

structure Bridge (b : Vane) (m : a.Move) : Prop where
  scan : a.morning → a.Scan (a.graph H) m

  cap (P : Plate K) (H₀ : Plate.Family K) :
    P.H = H₀ 0 → a.Backing H₀ → Gain h a.y H H₀ → a.capJet P

  issue {patch C r h' C₀ r₀} :
    a.Release patch (a.graph H) C r h' → a.Used patch →
    a.Clear C₀ r₀ (a.w 240) 0 → a.ahead C₀ C → a.Aura H C₀ →
    ∃ G msk, a.Return h H b C r G msk

end Wave

/-- Pure broad stationary energy. -/
def pale (z : Plate.Pt K) := OpticK.root (Legacy.clear z.1) z.2

class BorderTheory : Prop where
  border [Zoom] (a : Wave) (h : Hall K) (H : Plate.Family K) :
    a.Valid → a.Frame h → a.Backing H → a.Border h H

  bridge [Zoom] [Lamp] (a : Wave) (h : Hall K) (H : Plate.Family K) (b : Vane) (m : a.Move) :
    a.Valid → a.Frame h → a.Backing H → b.Clear a.p a.y a.z h H → a.Vista b m →
    a.Bridge h H b m

  free (a : Wave) (H : Plate.Family K) :
    a.Valid → a.y.age = 0 → a.p = standard → a.Backing H →
    (∀ z ∈ a.tube, Price (a.y.x * c 134.85)
      (H z.1.v (a.staticPoint z) - pale (a.staticPolar z).pt)) →
    (∀ z ∈ a.tube, Hol pale (disc (a.w 1) (a.staticPolar z).pt)) →
    ∀ x ∈ slab a.core, a.Free (a.graph H) x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
