module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInstalledSeat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitPreliminary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.MetricCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryDistrict
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClocks
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayout
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSeat

/-!
# Specifications for preliminary and restored wires

The wires go from the sending gate in epoch 0 to the receiving gate
in the epoch given by the board shift.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Transmit

variable [Epoch]

/-- Wire geometry, also for varied ideal wires during tuning. -/
structure TxStride (p : ℋ Port) (w : ℋ Wire) : Prop where
  ok : Ev (w.Ok stationI)
  start : Ev (w.cut 0 = gateTime)
  stop : Ev (w.cut w.n = gateTime + mark (board.shift p))
  many (n : ℕ) : Ev (n ≤ w.n)
  count : K.Bd 0 (fun [_] => (w.n : ℝ))
  short {i : ℋ ℕ} : Ev (i < w.n) → Ev ((w.leg i).Short stationI district maxSpan)
  compact {i : ℋ ℕ} : Ev (i < w.n) →
    ∃ (j : ℋ ℤ) (l : Leg),
      Leg.Converges ((w.leg i).shift (mark j)) l ∧ l.Short flatI district maxSpan
  limit {i : ℋ ℕ} {j : ℋ ℤ} : Ev (i < w.n) →
    ordinary.Dom ((w.leg i).t + mark j) 1 →
    ∃ l : Leg, Leg.Converges ((w.leg i).shift (mark j)) l ∧ l.Short flatI district maxSpan

/-- Station pose at a seat. -/
def seatPose [Cur] (p : Port) : Ray.Phase 3 :=
  (seat p.gate).center (optic.label p)

def TxPins [Cur] (p : Port) (n : ℕ) (P : Polygon) : Prop :=
  P.Pins n stationI gateTime (gateTime + mark (board.shift p))
    (seatPose p) (seatPose (board.dst p))

/-- Wire geometry for nominal wires. -/
structure TxDraft (p : ℋ Port) (w : ℋ Wire) : Prop extends TxStride p w where
  joined : Ev (w.Joined stationI)
  first : Ev (w.first.z = seatPose p)
  last : Ev (w.last.out stationI = seatPose (board.dst p))

/-- An allowed polygon perturbation. -/
structure TxPolyOK (p : ℋ Port) (P : ℋ Polygon) : Prop where
  pins : Ev (TxPins p (tempWire p).n P)
  near : Polygon.Near P ((tempWire p).polygon stationI) (tempWire p).n

/-- Admissible polygon and seed changes. -/
structure TxChoiceOK (p : ℋ Port) (P : ℋ Polygon) (u : ℋ Seed) : Prop extends TxPolyOK p P where
  tiny : Seed.Tiny u (tempWire p).n

structure TxRestored (p : ℋ Port) (P : ℋ Polygon) (u : ℋ Seed) : Prop where
  draft : TxDraft p (restore p P u)
  n : Ev ((restore p P u).n = (tempWire p).n)
  draws : Ev ((restore p P u).Draws stationI P (flex p P) u)
  near {i : ℋ ℕ} (j : ℋ ℤ) (l : Leg) : Ev (i < (tempWire p).n) →
    Leg.Converges (((tempWire p).leg i).shift (mark j)) l →
    Leg.Converges (((restore p P u).leg i).shift (mark j)) l

/-- Wire specifications used in placement. -/
class TxPrep : Prop where
  metric : MetricCv stationI flatI
  periodic (j : ℋ ℤ) : Ev (Function.Periodic stationI (X.cons (mark j) 0))
  temp {p : ℋ Port} : Ev (board.IsWire p) → TxDraft p (tempWire p)
  restored {p : ℋ Port} {P : ℋ Polygon} {u : ℋ Seed} :
    Ev (board.IsWire p) → TxChoiceOK p P u → TxRestored p P u
  regular {p : ℋ Port} {P : ℋ Polygon} {i : ℋ ℕ} :
    Ev (board.IsWire p) → TxPolyOK p P → Ev (i < (tempWire p).n) →
    Flex.Regular (flex p P i) i (tempWire p).n

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
