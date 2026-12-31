module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisJet
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Cap
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.TubeProbes

/-!
# Energy costs at infinity

Through a fixed conormal order, with a positive weight on squares,
we measure costs on time slices and on spacetime. The bulk cost is
strengthened by 1/x, or weakened by x for the components subject to
radial degeneracy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching
open SmoothBranching.Ultra Filter
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def bulkWeight (w : V 4 → ℝ) (weak : Bool) (z : V 4) : ℝ :=
  if weak then w z * x z else w z / x z

/-- Slice and bulk costs up to time `t`. -/
structure FarCost (u : Jet d.zone E) (w : V 4 → ℝ) (weak : Bool)
    (n : ℕ) (ε : Hy ℝ) (θ : Bool) (t : d.Time) : Prop where
  slice (r : d.Time) (hr : r ≤ t) :
    ∀ᶠ p in r.slice.probes, Ev (x p.x ≤ 1 / 8) →
      Jet.Cap d.vec p.x n θ u (ε * p.A / √(w p.x))
  bulk : ∀ᶠ p in t.bulk.probes, Ev (x p.x ≤ 1 / 8) →
    Jet.Cap d.vec p.x n θ u (ε * p.A / √(bulkWeight w weak p.x))

/-- Input for the energy estimate: costs bounded, and negligible
* away from spatial infinity;
* initially. -/
structure EnergyData (u : Jet d.zone E) (w : V 4 → ℝ) (weak : Bool)
    (n : ℕ) (ε : Hy ℝ) (t : d.Time) : Prop where
  bound : FarCost u w weak n ε false t
  init : FarCost u w weak n ε true 0
  compactSlice (r : d.Time) (hr : r ≤ t) :
    ∀ᶠ p in r.slice.probes, Ev (x p.x ≤ 1 / 8) → 1 ≲ x p.x →
      Jet.Cap d.vec p.x n true u (ε * p.A / √(w p.x))
  compactBulk : ∀ᶠ p in t.bulk.probes, Ev (x p.x ≤ 1 / 8) → 1 ≲ x p.x →
    Jet.Cap d.vec p.x n true u (ε * p.A / √(bulkWeight w weak p.x))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far
