module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.GeoWard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.Bog.API

/-!
# Keeping a seam witness

The shields supply a Killing witness in the seam even after perturbation,
if the perturbation is small through first order *on the seam*. We need
this weaker, localized stability for stations after destabilisation,
where global higher derivative norms can be very large.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum

set_option autoImplicit false

@[expose] public section

open Cyl Render Outward.Exact.Bog

theorem Shields.seamWitness {g : Tensor} (h : Shields g) : SeamWitness g :=
  h.seam

class SeamAPI : Prop where
  stable {g : Tensor} {p : ℕ} :
    Echo p g → 0 < p → Good g → IsCd 50 g → SeamWitness g →
    ∃ ε > 0, ∀ h, Good h → IsCd 2 h → (∀ x ∈ seam, ‖rj1 h x - rj1 g x‖ ≤ ε) → SeamWitness h

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum
