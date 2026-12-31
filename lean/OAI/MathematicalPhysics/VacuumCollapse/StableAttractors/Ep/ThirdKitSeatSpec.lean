module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInstalledSeat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayout
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInk
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneRequest
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusDetAddr

/-!
# Geometry and spacing of nominal seats

`Ep.Seated` gives internal properties of every seat (`SeatSpecs`),
external convergence, and spacing of all short-time rays at gates
as required at the start of wire placement (Kit.5). For printing
calibration (exact print momentum order and address).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
open Filter Topology

variable [Epoch]
open Kit Cyl Ray

local notation "gateZ " p:max =>
  (Ray.dir (Seat.center (seat (Port.gate p)) (Optic.label optic p)))
local notation "probeZ " a:max => (Ray.dir (Seat.center (seat a) Kit.ghost))

structure SeatSpecs [Cur] (C : ℝ) : Prop where
  time {a} : a ∈ board.gates → (seat a).x 0 = gateTime
  coframe {a} : a ∈ board.gates → Coframe (stationI (seat a).x) (seat a).A
  near {a} : a ∈ board.gates → dist (seat a).x site ≤ cluster
  size {a} : a ∈ board.gates → ‖(seat a).A‖ ≤ C ∧ ‖(seat a).A.inv‖ ≤ C
  label {p} : board.HasPort p →
    (optic.label p).Ok ∧ (optic.label p).freq ∈ Set.Icc C⁻¹ C
  freq_port {p} : board.HasPort p →
    freq ((seat p.gate).center (optic.label p)) ∈ Set.Icc C⁻¹ C
  carrier {p} : board.HasPort p →
    freq (gateZ p) = 1 ∧ event gateTime (gateZ p) = (seat p.gate).x
  regular {p} : board.Regular p → dist (gateZ p).2 design.fan ≤ design.gateRadius
  printing {p} : board.Printing p → dist (gateZ p).2 design.ink ≤ design.gateRadius
  print_ray {p late} : board.Prints p late →
    ∃ v, InkOK v ∧ (seat p.gate).center (optic.label p) = inkLaunch late v

  freq_probe {a} : a ∈ board.gates →
    freq ((seat a).center ghost) ∈ Set.Icc C⁻¹ C
  probe {a} : a ∈ board.gates →
    freq (probeZ a) = 1 ∧ event gateTime (probeZ a) = (seat a).x
  detector {a} : a ∈ board.gates → (board.node a).detect →
    dist (probeZ a).2 design.fan ≤ design.gateRadius
  request (p : Fifth.Probe) : dist (probeZ (detAddr p)) (probeRequest p) ≤ cluster ^ 3

class Seated : Prop where
  span : maxSpan = design.τ / 100
  specs : ∃ C : ℝ, 0 < C ∧ Ev (SeatSpecs C)
  center_cv {a : ℋ Addr} : Ev (a ∈ board.gates) → Cv (seat a).x site
  coframe_cv {a : ℋ Addr} : Ev (a ∈ board.gates) →
    ∃ A, Cv (seat a).A A ∧ Coframe (flatI site) A
  frame_cv {p : ℋ Port} : Ev (board.Regular p) →
    ∃ F, Cv ((seat p.gate).frame (optic.label p)) F ∧
      NullFrame (flatI site) F ∧ 0 < F 0 0 ∧ 0 < F.det ∧
      X.tail ((flatI site).mv (F.tp 0)) ∈ district.corridor site

  gate_gap {a b : ℋ Addr} :
    Ev (a ∈ board.gates) → Ev (b ∈ board.gates) → Ev (a ≠ b) →
    K.Lo 0 ((seat a).x - (seat b).x)
  angle {p q : ℋ Port} :
    Ev (board.HasPort p) → Ev (board.HasPort q) → Ev (p ≠ q) → Ev (p.gate = q.gate) →
    K.Lo 0 ((gateZ p).2 - (gateZ q).2)
  probe_angle {p : ℋ Port} :
    Ev (board.HasPort p) → Ev (board.node p.gate).detect →
    K.Lo 0 ((gateZ p).2 - (probeZ p.gate).2)
  stem_meet {p q : ℋ Port} {t : ℋ ℝ} :
    Ev (board.HasPort p) → Ev (board.HasPort q) → Ev (p ≠ q) →
    Ev (|t-gateTime| ≤ design.τ / 2) →
    ¬ K.Lo 0 ((flow stationI 0 gateTime t (gateZ p)).1 - (flow stationI 0 gateTime t (gateZ q)).1) →
    ((Ev (p.gate = q.gate) ∧ ¬ K.Lo 0 (t - gateTime)) ∨
      ∃ late : Bool, Ev (board.Prints p late ∧ board.Prints q late) ∧ ¬ K.Lo 0 (t - printTime late))
  probe_meet {p : ℋ Port} {a : ℋ Addr} {t : ℋ ℝ} :
    Ev (board.HasPort p) → Ev (a ∈ board.gates ∧ (board.node a).detect) →
    Ev (|t-gateTime| ≤ design.τ / 2) →
    ¬ K.Lo 0 ((flow stationI 0 gateTime t (gateZ p)).1 - (flow stationI 0 gateTime t (probeZ a)).1) →
    Ev (p.gate = a) ∧ ¬ K.Lo 0 (t - gateTime)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
