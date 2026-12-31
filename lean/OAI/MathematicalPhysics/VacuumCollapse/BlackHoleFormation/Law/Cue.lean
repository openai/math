module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourcePayoff

/-!
# Cues for safe labels

Promise uniform once we know that the labels in question are safe.
Determining the *open condition* ("eventually reach the zone") before
row extraction lets us thin to keep any required labels safe.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Filter Set SmoothBranching.Graph
open scoped Topology ContDiff Matrix.Norms.Elementwise
open SmoothBranching.ADS.Star (Core)

local notation "G" => (Set.ofPred (fun z : V 3 => rad z = 1))

structure Cue where
  beat : ℕ → ℝ
  zone : Set (V 3)
  promise : Set (V 3) → Payoff

namespace Cue

instance : Nonempty Cue :=
  (inferInstance : Nonempty Payoff).map (fun w => ⟨0, ∅, fun _ => w⟩)

def safe (q : Cue) (c : Core) : Set (V 3) :=
  {z | ∃ n, c.h.flow (q.beat n, z) ∈ q.zone}

structure Ready (q : Cue) (c : Core) : Prop where
  zone : IsOpen q.zone
  beat (n) : q.beat n ≤ 0
  dense : G ⊆ closure (G ∩ q.safe c)
  promise (S) : (q.promise S).safe = S
  success (S) : G ∩ S ⊆ q.safe c → (q.promise S).Success c

end Cue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
