module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.LogicLadder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.GeoWard

/-!
# Paired building blocks: effective ladder

The gas ladders needed by `Vacuum.LadderAPI`, with the optical and anchor
properties. Each stage is a path in a finite regularity gauge; `m n` asks
for additional geometric conditions (not for this many derivatives).
Stage zero prepares the shelf from a spherical anchor; stage `n+1` is
a piece of shelf with full chamber dynamics. Compare PRS I.A–E.

This is the output contract for the `Blocks` part of the construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl Render Vacuum DeckStat Set Filter

class BlocksAPI : Prop where
  blocks :
    ∀ᶠ l in atTop, ∀ m : ℕ → ℕ, ∃ gas : Ladder Seed, GasTrack l gas ∧
      (∀ n b t, Damping.Gentle (m n) (gas.arm n b t).1 ∧
        Course.Bare (m n) 1 (gas.arm n b t).1 ∧ Lit (gas.arm n b t).1) ∧
      (∀ n, n ≠ 0 → ∀ t, Course (m n) 1 (gas.spine n t).1) ∧
      (∀ B : ℝ, ∃ P : Plan,
        P.TwinReady l univ (met gas.anchor.1) (lightOf gas.anchor) ∧ B ≤ P.B)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
