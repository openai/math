module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.AP
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Basic

/-!
# Fronts through blocks
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Cell

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Edge

variable {P : Type} (c : Cell P)

/-- Speed on a block. -/
def ham (e : ℝ) (d : Cue P) (p : P) : Ham :=
  engine e d.lapse (c.u p)

/-- Propagated front. -/
def front (e : ℝ) (d : Cue P) (p : P) (f : Front) (t : ℝ) : Front :=
  (c.ham e d p).advance 0 f t

/-- Successful propagation. -/
abbrev Ride (e : ℝ) (d : Cue P) (p : P) (f : Front) : Prop :=
  (c.ham e d p).Ride 0 f d.T c.top

/-- Final front family. -/
def finish (d : Cue P) (F : P → Front) : P → Front :=
  fun p => c.front 1 d p (F p) d.T

variable [TopologicalSpace P]

/-- Successful propagation ending at given fronts, for parameters near K. -/
def Rides (d : Cue P) (K : Set P) (F G : P → Front) : Prop :=
  ∀ᶠ p in 𝓝ˢ K, c.Ride 1 d p (F p) ∧ c.finish d F p = G p

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Cell
