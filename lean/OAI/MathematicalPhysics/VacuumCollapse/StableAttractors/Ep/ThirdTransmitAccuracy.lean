module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitTarget
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Spin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSeat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensGateClock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Lift

/-!
# Wire transmission test

See Kit.4. On cylinder time slices through gate centers, true rays from
the entrance phase sheet meet the desired exit poses up to very high
accuracy, and have the desired screen rotation at power accuracy.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Transmit

variable [Epoch]

section
variable [Cur]

def txTime (p : Port) (i : ℤ) : ℝ :=
  (sillAt p.gate i).time

def txPose (p : Port) (i : ℤ) : X 3 → Ray.Phase 3 :=
  (sillAt p.gate i).pose (optic.label p) (optic.chirp p)

/-- Gate's central unchirped frame. -/
def txFrame (p : Port) (i : ℤ) : Mat 4 :=
  (sillAt p.gate i).coframe.inv.mm (optic.label p).frame

def txOutTime (p : Port) (i : ℤ) : ℝ :=
  txTime (board.dst p) (i + board.shift p)

def txOutPose (p : Port) (i : ℤ) (y : X 3) : Ray.Phase 3 :=
  txPose (board.dst p) (i + board.shift p) (txTarget p y)

def txOutFrame (p : Port) (i : ℤ) (b : X 2) : Mat 4 :=
  ((txFrame (board.dst p) (i + board.shift p)).mm (spin (optic.tx p).R)).mm (tilt b)

end

structure TxAccurate (p : ℋ Port) (i : ℋ ℤ) : Prop where
  flows {y : ℋ (X 3)} : H.Bd (-0.995) y →
    Ev (Ray.Flows (ER.tensor g0) 0 (txTime p i) (txOutTime p i) (txPose p i y))
  flow {y : ℋ (X 3)} : H.Bd (-0.995) y →
    K.Bd (-10) (Ray.flow (ER.tensor g0) 0 (txTime p i) (txOutTime p i)
      (txPose p i y) - txOutPose p i y)
  center : K.Negl (Ray.flow (ER.tensor g0) 0 (txTime p i) (txOutTime p i)
    (txPose p i 0) - txOutPose p i 0)
  rotation :
    ∃ b : ℋ (X 2), H.Bd 0 b ∧ ∀ {r : ℝ} {y : ℋ (X 3)},
      -1 ≤ r → r ≤ -0.995 → H.Bd r y →
      H.Bd (r + 0.981)
        ((Ray.transport (ER.tensor g0) 0 (txTime p i) (txOutTime p i)
            (txPose p i y)).mm (txFrame p i) - txOutFrame p i b)

class TxAccurateAll : Prop where
  tx {p : ℋ Port} (i : ℋ ℤ) : Ev (board.IsWire p) → TxAccurate p i

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
