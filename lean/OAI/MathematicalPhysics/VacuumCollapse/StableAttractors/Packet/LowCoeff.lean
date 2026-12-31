module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Lead

-- internal

/-!
# Field bounds for the low wave coefficients

Facade: direct estimates from the graded jet calculus used in the positive branch construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false

public section
noncomputable section

open ER PS
open scoped Matrix.Norms.Elementwise

variable {S : Scope} {P : Patch S} {G : ℋ Glass}

theorem Patch.Fits.wave (hg : P.Fits G) :
    P.Field (0.024 * S.r) G.wave := /-impl-/
  ((Node.geo ⟨G, hg⟩).wave .e).okMat

theorem Patch.Fits.wave_p (hg : P.Fits G) :
    P.Field 0 (fun x => (G.wave x).p) := /-impl-/
  ((Node.geo ⟨G, hg⟩).wp .e).okMat

theorem Scope.regular_accel1 (S : Scope) : S.Regular 1 (fun G => accel1 G.wave) := /-impl-/ by
  refine Pen.regular ⟨fun G => accel1 G.wave, .full, ?_⟩
  intro P _ _ _ hg hh
  have h := hg.a1 Rule.e hh
  simp only [Rule.a1_eq] at h
  simpa using! h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
