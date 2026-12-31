module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Guarantee
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Cargo.RedInput

/-!
# A supply of allowable old material

Take a row, with seed regularity advanced sufficiently for the
requested order. We obtain a bi-Lipschitz sphere bijection: this
is the limiting address, mapping from the pulse side to the labels
in the old fold. We may now choose pulse-side target directions, a
rotation to precompose with this bijection, refine the row keeping
its center and specify a desired open spot containing the target
addresses. We obtain a cap radius, independently of the later mass.
We may also prescribe a Lorentz frame. For each mass we have a
supply of ideal cargos with control on the appropriate depth
scale, allowing the perturbations for the
pulse experiment. All realized old solutions used in these tickets
carry the guarantee — in particular the cap addresses are in
the chosen spot, and their bridges to the early-normalized
markings respect the prescribed frame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option autoImplicit false

public section
open SmoothBranching
open SmoothBranching.ADS _root_.Star SmoothBranching.ADS.Star
open scoped Matrix

class TicketAPI : Prop where
  supply [CoreKit] [CoreClean] {J k : ℕ} (hk : k + 5000 ≤ J)
      {row : Row} (hr : row.Valid J) :
    ∃ A, SphereIso A ∧
      ∀ row' : Row, row'.Valid J → row'.sample = row.sample → row'.mass = row.mass →
      ∀ R : Mat 3 3, Rᵀ * R = 1 →
      ∀ {target safe}, IsClosed target → IsOpen safe →
        Set.MapsTo (fun n => A (R *ᵥ n)) target safe →
      ∃ cap > 0, ∀ G : Mat 4 4, NP.Alt.Sphere.Frame G → ∀ m : ℝ, 0.9 < m →
        Cargo.Supply (allowable (warranty row' ⟨target, cap, safe⟩ G) k) k m

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old
