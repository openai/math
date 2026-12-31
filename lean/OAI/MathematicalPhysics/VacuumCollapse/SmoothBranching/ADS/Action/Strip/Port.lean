module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Data
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Gate

/-!
# Identification at launch

On a short interval where the action seed is on-shell it is a copy
of the prescribed launch geometry, respecting the wall marking.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Years
open scoped FastInstances FastInstances.Normed

open Set WGeo
open scoped ContDiff

variable [Request] [Design] [Scene]
variable [Dial] [Fleet] [Seed] [Launch.Decks]

section
variable [Voyage] [UIdx]

def window : Set ESU :=
  {p | p.1 ∈ Icc (time (-1)) (time 6) ∧ 0 ≤ ESU.z p}

/-- Columns in cylinder frame. -/
def seamMat (w : Control) (p : ESU) : Mat 4 4 :=
  Matrix.of fun i j => Ederiv j (seam w) p i

structure Window [Wave.Puffer] [Yard] (w : Control) : Prop where
  smooth : Cm ESU ∞ (seam w)
  small : ∀ p ∈ window,
    jnorm 1 (seam w ∘ ESU.exp - id) (ESU.log p) ≤ M ^ (0.3 : ℝ)
  maps : MapsTo (seam w) window Launch.deck
  boundary : ∀ p ∈ window, Canvas.factor 1 (seam w p) = 0 ↔ ESU.z p = 0
  mark : ∀ p ∈ window, ESU.z p = 0 →
    Canvas.mark 1 (seam w p) = Yard.mark (ESU.stereo p)
  metric : ∀ p ∈ window, 0 < ESU.z p →
    (ESU.z p ^ 2)⁻¹ • (seed w p).metric =
      pull (Canvas.phys 1 (Launch.launch w) (seam w p)) (seamMat w p)

end

class PortAPI [Wave.Puffer] [Yard] : Prop where
  window [Voyage] : Ev (∀ w ∈ controlSet, Window w)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip
