module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensDuctGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitCast
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensShot

/-!
# Route tracking

`Built` is the package after constructing a duct (Street and Around)
and before drawing geographic conclusions. In particular a `Road`:
matching pose direction against the nominal kit. See Track for the
latter information on its own, specialized to duct poses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep Kit

variable [Epoch]

def follows (p : ℋ Port) (i : ℋ ℤ) (t : ℋ ℝ) (z : ℋ Pose) : Prop :=
  ¬ K.Lo 0 (Ray.dir z - Ray.dir ((Cast.stem p i).pose t))

def followsLeg (l : ℋ Leg) (t : ℋ ℝ) (z : ℋ Pose) : Prop :=
  ∃ u θ : ℋ ℝ, Ev (l.Stage u θ) ∧ (¬ K.Lo 0 (t - u)) ∧
    ¬ K.Lo 0 (Ray.dir z - Ray.dir (l.pose stationI u θ))

/-- At a given time and pose, close to the applicable parts of the
nominal route, at the same (or close) cylinder time. -/
structure Road (p : ℋ Port) (i : ℋ ℤ) (t : ℋ ℝ) (z : ℋ Pose) : Prop where
  launch : (¬ K.Lo 0 (t - (gateTime + mark i))) → follows p i t z
  free : Ev (¬ board.IsWire p) → follows p i t z
  wire {j : ℋ ℕ} : Ev (board.IsWire p) →
    Ev (j < (wireAt p i).n) →
    Ev (t ∈ Set.Icc ((wireAt p i).leg j).start ((wireAt p i).leg j).stop) →
    followsLeg ((wireAt p i).leg j) t z
  tail : Ev (board.IsWire p) →
    (¬ K.Lo 0 (max (gateTime + mark (i + board.shift p) - t) 0)) →
    follows (board.dst p) (i + board.shift p) t z

/-- Away from all bends (of nominal kit). -/
def rural (x : ℋ (X 4)) : Prop :=
  ∀ l : ℋ Kit.Lens, Ev l.Ok → K.Lo 0 (x - l.pt)

/-- Estimates on a duct, also tracking and some improved rates. -/
structure Built (p : ℋ Port) (i : ℋ ℤ) : Prop extends DuctGood p i where
  start : Ev ((duct p i).birth = gateTime + mark i)
  stop_free : Ev (¬ board.IsWire p) →
    Ev ((duct p i).stop = (Cast.stem p i).stop 50)
  stop_wire : Ev (board.IsWire p) →
    Ev ((duct p i).stop = (Cast.stem (board.dst p) (i + board.shift p)).stop 50)
  road {x : ℋ (X 4)} :
    Duct.Inside (duct p i) x → Road p i (x 0) ((duct p i).pose x)
  birth_slow {q : ℋ (X 4)} :
    Duct.Here (duct p i) q → (¬ K.Lo 0 (q 0 - (duct p i).birth)) →
    Duct.Sound (duct p i) (ER.tensor g0) q (0.99 * a) (0.99 * a)
  slow {q : ℋ (X 4)} :
    Duct.Here (duct p i) q → Ev (board.Regular p) → rural ((duct p i).emb q) →
    Duct.Sound (duct p i) (ER.tensor g0) q (0.99 * a) (0.99 * a)
  thick_slow {q : ℋ (X 4)} :
    Duct.Here (duct p i) q → Ev (board.IsWire p ∧ board.thick p) →
    rural ((duct p i).emb q) →
    Duct.Sound (duct p i) (ER.tensor g0) q (0.81 * a) (0.81 * a)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens
