module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitCast

/-!
# Ducts shadow nominal rays

Tracking in position and momentum direction: compare Road for
general poses. Here state it directly on the duct. See Track for the proof.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open Kit

@[expose] section
variable [Epoch]

/-- Shadow at a duct point belonging to the initial or final stem. -/
def StemTrace (p : ℋ Port) (i : ℋ ℤ) (x : ℋ (X 4)) (p' : ℋ Port) (j : ℋ ℤ) : Prop :=
  ¬ K.Lo 0 (Ray.dir ((duct p i).pose x) - Ray.dir ((Cast.stem p' j).pose (x 0)))

/-- Shadow at a duct point between the cuts of some leg. -/
def LegTrace (p : ℋ Port) (i : ℋ ℤ) (x : ℋ (X 4)) (l : ℋ Leg) : Prop :=
  ∃ u θ : ℋ ℝ, Ev (l.Stage u θ) ∧ (¬ K.Lo 0 (x 0 - u)) ∧
    ¬ K.Lo 0 (Ray.dir ((duct p i).pose x) - Ray.dir (l.pose stationI u θ))

/-- End time and shadowing in each relevant zone. -/
structure DuctTrack (p : ℋ Port) (i : ℋ ℤ) : Prop where
  stop_free : Ev (¬ board.IsWire p) →
    Ev ((duct p i).stop = (Cast.stem p i).stop 50)
  stop_wire : Ev (board.IsWire p) →
    Ev ((duct p i).stop = (Cast.stem (board.dst p) (i + board.shift p)).stop 50)
  launch {x : ℋ (X 4)} : Duct.Inside (duct p i) x →
    (¬ K.Lo 0 (x 0 - (duct p i).birth)) → StemTrace p i x p i
  free {x : ℋ (X 4)} : Duct.Inside (duct p i) x →
    Ev (¬ board.IsWire p) → StemTrace p i x p i
  wire {x : ℋ (X 4)} {j : ℋ ℕ} : Duct.Inside (duct p i) x →
    Ev (board.IsWire p) →
    Ev (j < (wireAt p i).n) →
    Ev (x 0 ∈ Set.Icc ((wireAt p i).leg j).start ((wireAt p i).leg j).stop) →
    LegTrace p i x ((wireAt p i).leg j)
  tail {x : ℋ (X 4)} : Duct.Inside (duct p i) x →
    Ev (board.IsWire p) →
    (¬ K.Lo 0 (max (gateTime + mark (i + board.shift p) - x 0) 0)) →
    StemTrace p i x (board.dst p) (i + board.shift p)

class DuctTracks : Prop where
  track {p : ℋ Port} (i : ℋ ℤ) : Ev (board.HasOut p) → DuctTrack p i

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
