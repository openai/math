module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Match.Tip
public import OAI.MathematicalPhysics.NewtonianGravity.FlowDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Site

/-!
# Isolated readings on a column

Conditions on a fixed hyperbolic access and on an individual reference
when using it.
-/

@[expose] public section

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity

namespace One.Match

open Three (Dim TerminalSite)
open Two.Final (Access)

variable {D : Dim}

/-- Access requirements, apart from choice of wide axis. -/
structure Certified (wall : Triple.Split) (rule : ℝ → ℝ) (side : Side)
    (t : TerminalSite D) (a : Access D.d) : Prop where
  valid : a.Valid t.plant
  split : a.chart.cut.split = wall
  far : a.chart.Far rule
  out : a.out = (side == .future)

/-- Reference agrees with readings on the finite-depth column, on
its specified hyperbolic access and wide placement. -/
structure OnColumn (t : TerminalSite D) (a : Access D.d) (n : ℕ)
    (W : Three.Side → Root D.d) (tip : Tip D.d) : Prop where
  narrow : dist tip.root a.X ≤ t.rad a / 2
  orbit : tip.orbit = (t.read a n (t.plant.p, W a.out, tip.root)).1.1
  level : tip.level = tip.yaw - (t.read a n (t.plant.p, W a.out, tip.root)).2

/-- Allow total tables even with no valid accesses. -/
lemma nonempty_access (d : ℕ) : Nonempty (Access d) := by
  let c : Two.EpochCut := ⟨.A, 0, 0⟩
  refine' ⟨⟨false, ⟨c, c, 1, ∅⟩,
    (.mk c .past ∅ ∅ 0 0 0 isOpen_empty isOpen_empty ..), 0⟩⟩
  all_goals exact fun h => False.elim h

end One.Match
end OAI.MathematicalPhysics.NewtonianGravity
