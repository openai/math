module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Heat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Lane.Shipping
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo.Traverse
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.TravelKit.Travel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo.Motor.Run
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Convoy

/-!
# Passages through lit layouts

Movement of era bids from the camps of a lane to its rows.
Only the route from the slow camp to the rows is needed in wages.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

set_option autoImplicit false

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup _root_.Filter _root_.Topology
open Supply Emission Mountain Latitude Cache Probe Clearance

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    {W : Hanger g} {α : Preamble W}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
    {e : Ephemeris α} {D : Daylight g.setup}

namespace Ephemeris.Accepted

variable (h : e.Accepted D)

include h

/-- Sampling continuity of the era fee: the quantities are allowed
to vary upon sampling (only convergence is required). -/
lemma fees {s : Sweep α U V} {N} (p : s.OK N) (d j) (pos : 0 < j) :
    Fees (reel U V) (α.pair d).face (α.strait d j).Wide
      (e.rRoll d s.x s.p j) (fun i => e.rRoll d (s.y i) (s.row i) j) := by
  refine ⟨α.fee d j, fun _ => α.fee d j, (h.quoted.r p.lit d j pos).fee,
    p.rows.mono fun _ row => (h.quoted.r row d j pos).fee, ?_⟩
  intro q qs _ appr Ω
  exact (Gig.rate_tendsto_qty
    (fun i => (g.clock.speed_pos _ i).ne')
    (fun a _ => Rat.continuous_coe_real.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp appr.tendsto a))).const_mul _

variable [TravelKit]

lemma scan {s : Sweep α U V} {N} (p : s.OK N) (d) :
    (α.dial d).Passage g.setup (.scan (α.rCrew _) (reel U V) s.p.m)
      (e.rBids d s.x s.p) (fun i => e.rBids d (s.y i) (s.row i)) :=
  (α.motor d).scan (n := s.p.m) (g := e.rRoll d s.x s.p) (α.rCrew _) (reel U V)
    (fun i => e.rRoll d (s.y i) (s.row i))
    (h.anchor p.lit d)
    (fun _ u => p.rows.mono fun _ row => (h.anchor row d).charter (α.motor d) u)
    p.ci Function.bijective_id
    (p.choir h.rooted.ru (α.side d).nonempty (α.side_sub d))
    (p.choir h.rooted.ru (α.side (!d)).nonempty (α.side_sub (!d)))
    (fun j pos => (h.traffic.sample p d j pos).both)
    (h.fees p d)

/-- Through the lit ribbon to the rows. -/
lemma passage {L : Lane α U V} {r : L.Layout}
    (p : L.OK) (valid : L.Valid r) (d) :
    (α.dial d).Passage g.setup (L.voyage r)
      (e.rBids d L.x (α.seat L.pad))
      (fun i => e.rBids d (L.w i).glow (α.seat (L.tape.strip i))) := by
  have sent := fun δ =>
    Lane.sent p valid h.rooted.ru (α.side δ).nonempty (α.side_sub δ)
  have lit := Lane.lit p valid 0
  have a := fun i => h.anchor (lit i) d
  have rise := fun i j (l : Camp.Leg i j) q pos =>
    h.traffic.rise (lit i) (lit j) (Lane.inc p valid l) d q pos
  refine Thermo.passage_mail
    (u := fun i => e.rBids d L.x (r.route.pack i)) ?_ ?_ ?_ .a
  · exact h.scan (p.sweep 0) d
  · intro i j l
    exact (α.motor d).incl _ (a i) (a j) (fun q pos => (rise i j l.leg q pos).both)
      ((sent d).incl l.leg)
      ((sent (!d)).incl l.leg)
  · intro i j l
    exact (α.motor d).back _ (a i) (a j) (fun q pos => (rise i j l.leg q pos).both)
      ((sent d).fastLeg (c := α.gCrew) l)
      ((sent (!d)).fastLeg (c := α.gCrew) l)

end Ephemeris.Accepted

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
