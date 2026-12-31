module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Road.Ready
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Anchor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Center.Dock

/-!
# Branched preliminary road

Output for the input half-infinite path to PRS IV.A, including
branch-offs to the quiet anchor and to regular fillings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section

open Cyl PRS.Cone Cone.Center

structure Road.Branched (k : ℕ) (a : Road) (deck : Fabric) : Prop extends Road.Ready k a where
  anchor : G.Anchor (met deck)
  wardDeck : Vacuum.Hardened deck
  pre : ∃ p, RootPath k p deck (a.raw 0 0)
  dock (n : ℕ) : ∃ p g, RootPath (k + n) p (a.raw n 0) g ∧ Dock (k + n) (k + n) g

class FoyerAPI : Prop where
  road : ∃ K, ∀ k : ℕ, K ≤ k → ∃ a deck, Road.Branched k a deck

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
