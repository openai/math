module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Stave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloInvoiceBasic

/-!
# Program sample agreement criterion

For comparing two solves with a common needle but possibly
different ink. Localized to a region in spacetime. We require
agreement not just at aperture centers, but also for remote
samples taken by nearby mesh on a slope; see `Samples`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.Panel

set_option autoImplicit false

@[expose] public section

open ZoomCalc Rotate

variable [Request] [Design] [Forecast] [Zoom]

def Chimes (U : Set K4) (p r : Panel) : Prop :=
  let s := p.lobby.stave p.cell
  ∀ (l : p.staff.Lane) (e t) {z x},
    z ∈ offsets s →
    x ∈ Samples (p.w 20000) (offsets s) U (s.wing e) →
    p.ink l e t (z, x) = r.ink l e t (z, x)

theorem Chimes.of_ink {U} {p r : Panel} (h : p.ink = r.ink) : Chimes U p r :=
  fun _ _ _ _ _ _ _ => by rw [h]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.Panel
