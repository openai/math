module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamEvent
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Route
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWork
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensGateClock

/-!
# Actual tube incidences

Geometry on the installed ducts up to their stopping sections.
After tuning, actual track overlap is confined to the expected
vertex occurrences. See Kit.4–5 and Beam.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Kit

variable [Epoch]

/-- A visited vertex contact: the central ray is accurate to width,
with no early outflow. -/
structure Visited (p : ℋ Port) (i : ℋ ℤ) (v : ℋ Vertex) (j : ℋ ℤ) : Prop where
  birth : Ev (v = p.birth → vertexTime v j = (duct p i).birth)
  second : Ev (v ≠ p.birth) →
    Ev ((duct p i).birth < vertexTime v j) ∧
    K.Lo 0 (vertexTime v j - (duct p i).birth)
  stop : Ev (vertexTime v j < (duct p i).stop)
  buffer : K.Lo 0 ((duct p i).stop - vertexTime v j)
  here : Duct.Here (duct p i) (X.cons (vertexTime v j) 0)
  center : K.Bd (-a) ((duct p i).emb (X.cons (vertexTime v j) 0) - event v j)
  early {x : ℋ (X 4)} :
    Duct.Inside (duct p i) x →
    (¬ K.Lo 0 (max ((duct p i).time x - vertexTime v j) 0)) →
    Ev (x ∈ work 20)

class Routing : Prop where
  vertex (v : ℋ Vertex) (i : ℋ ℤ) :
    Ev (board.HasVertex v) →
    (¬ K.Lo 0 (event v i - nominal v i)) ∧ ordinary.Dom (vertexTime v i - mark i) 1
  seat (p : ℋ Port) (i : ℋ ℤ) : Ev (board.HasPort p) →
    ¬ K.Lo 0 (Ray.dir ((sillAt p.gate i).center (optic.label p)) - gateZ p)
  distinct {v w : ℋ Vertex} {i j : ℋ ℤ} :
    Ev (board.HasVertex v) → Ev (board.HasVertex w) →
    (¬ K.Lo 0 (event v i - event w j)) → Ev (v = w ∧ i = j)
  visit {p : ℋ Port} {i : ℋ ℤ} {v : ℋ Vertex} {j : ℋ ℤ} :
    Ev (Visits p i v j) → Visited p i v j
  through {p : ℋ Port} {i : ℋ ℤ} {x : ℋ (X 4)} {v : ℋ Vertex} {j : ℋ ℤ} :
    Ev (board.HasOut p) → Duct.Inside (duct p i) x → Ev (board.HasVertex v) →
    (¬ K.Lo 0 (x - event v j)) → Ev (Visits p i v j)
  contact {p q : ℋ Port} {i j : ℋ ℤ} {x y : ℋ (X 4)} {d : ℝ} :
    Ev (board.HasOut p) → Duct.Inside (duct p i) x →
    Ev (board.HasOut q) → Duct.Inside (duct q j) y →
    Ev ((p, i) ≠ (q, j)) → -a ≤ d → d < 0 →
    K.Bd d ((duct p i).labels x) → K.Bd d ((duct q j).labels y) → K.Bd d (x-y) →
    K.Lo 0 ((Ray.dir ((duct p i).pose x)).2 - (Ray.dir ((duct q j).pose y)).2) ∧
    ∃ (v : ℋ Vertex) (k : ℋ ℤ),
      Ev (Visits p i v k ∧ Visits q j v k) ∧ K.Bd d (x - event v k)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
