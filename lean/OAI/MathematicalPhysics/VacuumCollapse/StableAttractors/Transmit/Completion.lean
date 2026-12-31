module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitAccuracy
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitWireOn
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensMatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryDistrict
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.BandCell
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.TestDesk
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Prep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneSolved
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensChainAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitReading
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitWireOn

/-!
# Transmission through tuned wires

Now we have the desk, the geometric realization (also transferred
to low pass), and the simultaneous tuning result.

* `mission`: we're in the running-rig setting at low pass.
* `delivery`: matched bands by the single-cell theory; long-chain
  estimates from the realization theory; endpoint matching to the gates.
* `Delivery.accurate`: use the through-wire estimates of BandChain.
* Exporting the results: package them as `matchResult` and
  `accuracyResult`, which let us prove both `TxMatches` on the
  phase planes and `TxAccurateAll` (using also periodicity of low pass).

See Lens for the geometric realization and long-chain estimates,
MatchAPI and AccuracyAPI for the final statements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

set_option autoImplicit false

noncomputable section

open scoped Tactic.Generic
open Ep
open scoped Cache

/-! ## Using the simultaneous tuning -/

section

variable [Epoch]

abbrev low [Cur] := ER.tensor g0

abbrev finalRig [Cur] (p : Port) := rig tuned low p

def Solved := K.Negl (sound tuned)

theorem unit : Ev (‖tuned‖ ≤ 1) :=
  Ev.all tuned_norm

variable [Desk] [TunedOptics]

theorem to_low : Change tuned low tuned (actual tuned) where
  left := ⟨unit, TunedOptics.mimic⟩
  right := Desk.trial unit
  close := by simp only [sub_self]; exact fun _ => .zero
  moves := TunedOptics.transfer

theorem mission {p : ℋ Port} (hp : Active p) (h : Solved) :
    Rig.Running (finalRig p) p := by
  have ht := to_low
  apply ht.left.running _ hp
  change K.Negl (measure tuned (actual tuned)) at h
  simpa using ht.negl.add h

end

section

variable [Epoch]

abbrev W [Cur] (p : Port) := txWire tuned.1 p

abbrev B [Cur] (p : Port) := (finalRig p).trace

abbrev tailFrame [Cur] (p : Port) (i : ℤ) :=
  (txFrame (board.dst p) (i + board.shift p)).mm (spin (optic.tx p).R)

/-- Ready to read off transmission, including at shifted epochs. -/
structure Delivery (p : ℋ Port) (i : ℋ ℤ) : Prop where
  chain : Chain (W p) low (B p) (aperture (lensPrice p))
  start : Ev (txTime p i = (W p).cut 0 + mark i)
  stop : Ev (txOutTime p i = (W p).cut (W p).n + mark i)
  entrance : Ev (txPose p i = (B p 0).line)
  exit : Ev (txOutPose p i = (B p (W p).n).line)
  frame : H.Bd (-0.2) (txFrame p i - (B p 0).frame)
  tail : H.Bd (-0.2) (tailFrame p i - (B p (W p).n).frame)

open Program

theorem first [Cur] {p : Port} (h : (finalRig p).q.Sound p) :
    B p 0 = (startCard tuned p).band (gate p) (Mat.one 3) := by
  have z : (finalRig p).seam 0 = startCard tuned p := by
    change book tuned p 0 = _
    rw [book, ite_eq_left rfl]
  rw [← z]
  exact (finalRig p).trace_start h

theorem last [Cur] {p : Port} (h : (finalRig p).q.Sound p) :
    B p (W p).n = (endCard tuned p).band (dest p) (matrixGoal p) := by
  have z : (finalRig p).seam (finalRig p).q.count = endCard tuned p := by
    change book tuned p (finalRig p).q.count = _
    rw [book, ite_eq_right h.count_pos.ne',
      ite_eq_left (show (finalRig p).q.count = (nominal p).count from rfl)]
  rw [← z]
  exact (finalRig p).trace_stop h

theorem delivery [Desk] [TunedOptics]
    {p : ℋ Port} (hp : Active p) (solved : Solved) (i : ℋ ℤ) :
    Delivery p i := by
  let run := mission hp solved
  have sound := run.safe.sound
  have gates : Handshake p tuned i (sillAt p.gate i)
      (sillAt (board.dst p).gate (i + board.shift p)) :=
    hp.handshake (Desk.sills unit) i
  constructor
  · exact ⟨run.relay, run.zoom,
      TunedOptics.chain hp.isWire run.relay.matched⟩
  · evt [sound, gates.time] with h t
    exact t.trans (congrArg (· + mark i) h.cut_first.symm)
  · evt [sound, gates.out_time] with h t
    exact t.trans (congrArg (· + mark i) h.cut_last.symm)
  · evt [sound, gates.pose] with h t
    rw [first h]
    funext y
    change txPose p i y = (startCard tuned p).send _
    rw [Mat.one_mv, t]
    rfl
  · evt [sound, gates.out_pose] with h t
    rw [last h]
    exact funext (fun y => (t y).symm)
  · apply gates.frame.congr
    evt [sound] with h
    rw [first h]; rfl
  · apply gates.out_frame.congr
    evt [sound] with h
    rw [last h]; rfl

theorem repeating_low [Cur] (h : Cyl.Periodic g0 Δ) :
    Repeating low :=
  fun i x => congrArg ER.unpack (h.int_mul i x)

theorem Delivery.accurate {p : ℋ Port} {i : ℋ ℤ} (d : Delivery p i)
    (periodic : Ev (Cyl.Periodic g0 Δ)) : TxAccurate p i := by
  have hp := periodic.mono (fun h => repeating_low h i)
  constructor
  · intro y hy
    evt [d.start, d.stop, d.entrance, hp, d.chain.flows hy] with s t e hp g
    rw [s, t, e, Ray.flows_periodic hp]
    exact g
  · intro y hy
    apply ((d.chain.position hy).mono (by norm_num : (-20:ℝ) ≤ -10)).congr
    evt [d.start, d.stop, d.entrance, d.exit, hp] with s t e f hp
    rw [s, t, e, f, Ray.flow_periodic hp]
    rfl
  · apply d.chain.center.congr
    evt [d.start, d.stop, d.entrance, d.exit, hp] with s t e f hp
    rw [s, t, e, f, Ray.flow_periodic hp]
    rfl
  · refine ⟨_, d.chain.paid_bd (Ev.all le_rfl), ?_⟩
    intro r y hr hr' hy
    apply (d.chain.rotation d.frame d.tail hr hr' hy).congr
    evt [d.start, d.stop, d.entrance, hp] with s t e hp
    rw [s, t, e, Ray.transport_periodic hp]
    rfl

end

theorem deliveries : Usually (∀ p : ℋ Port, Ev (board.IsWire p) →
    ∀ i : ℋ ℤ, Delivery p i) := by
  generic e =>
    have := demand% desk
    have := demand% tunedOptics
    exact fun _ hp => delivery (TxBase.active hp) (demand% tuned_tx)

public theorem matchResult : Usually (∀ p : ℋ Port, Ev (board.IsWire p) →
    ∃ P : ℋ Wire.Plan,
    Wire.Matched (txWire tuned.1 p) (ER.tensor g0) stationI P ∧
    Ev (P.ctr 0 = txPose p 0 0) ∧
    Ev (P.ctr (txWire tuned.1 p).n = txOutPose p 0 0) ∧
    Ev (P.pl 0 = fderiv ℝ (txPose p 0) 0) ∧
    Ev (P.pl (txWire tuned.1 p).n = fderiv ℝ (txOutPose p 0) 0)) := by
  generic e =>
    intro p hp
    have d := (demand% deliveries) p hp 0
    refine ⟨plan (B p), d.chain.toRelay.matched, ?_, ?_, ?_, ?_⟩
    · exact d.entrance.mono fun h => congrFun h.symm 0
    · exact d.exit.mono fun h => congrFun h.symm 0
    · evt [d.entrance] with h; rw [h]; rfl
    · evt [d.exit] with h; rw [h]; rfl

public theorem accuracyResult :
    Usually (Ev (Cyl.Periodic g0 Δ)) → Usually TxAccurateAll := by
  intro h
  generic e =>
    exact ⟨fun i hp => ((demand% deliveries) _ hp i).accurate (demand% h)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit
