module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCalibration
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonTubePlanner
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverInterface

/-!
# Planner contract

ELens.1–5: estimates and calibration of planned tube and annulus.

* `Request`: host with admissible bid.
* `Delivery`: conclusions. Estimates including variation;
  and witness that the design is achieved (criteria for lensing).
* Main result `Usually Plannable`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ribbon

variable [Epoch] {n : ℕ}

/-- Icon and label close to a trial setting (do not test lift here).
Required accuracy better than shutter (more stringent than needed here). -/
def ProperBid (i : ℋ Kit.Lens) (b : ℋ Bid) :=
  ∃ k : ℋ TxKnob, Ev (‖k‖ ≤ 1) ∧
    K.g.Dom (b - i.bid k ((i.txLeg k).before stationI) b.2.2) (shutter ^ 10)

namespace Reed
open Filter Topology
variable (D : Reed n) (i : ℋ Kit.Lens) (b : ℋ (X n → Bid))

/-- Exact choice of scale gradient near the waist, including variations. -/
def Grounded : Prop :=
  ∀ x : ℋ (X 4), Fleck x ((rail i).line 0) →
    Ev (∀ᶠ z : X n × X 4 in 𝓝 (D.p, x),
      ER.Raw.z ((D.L z.1).a z.2) = -Pi.single 0 1)

/-- Valid plot (here at most one parameter). Interior host as in the
tube builder, price independent of time, exact local scale slot;
icon and especially transverse label vary slowly. -/
structure Request : Prop extends D.Inner (rail i) where
  uniform : D.Uniform
  grounded : D.Grounded i
  lanes : n ≤ 1
  bid : ProperBid i (b D.p)
  icon : K.g.Sym ⊤ (fun q => (b q).1) D.p (salt • D.pc 0) 1 Mask.simple
  label : K.g.Drift ⊤ (fun q => (b q).2.1) D.p (salt • D.pc 0) (album i).s.ℓ Mask.simple
  lift : (D.test (rail i)).LiftOK D.p (fun q => (b q).2.2)

/-- Recipes. -/
def plans : ℋ (X n → Planner) :=
  fun q => i.plan (D.L q) (b q)

/-- Seeds for building tubes. -/
def seeds : ℋ (X n → Seed) := fun q => (D.plans i b q).seed

/-- Prescribed incoming data. -/
def ink : ℋ (X n → Incoming) := fun q => i.impress (D.L q) (b q)

/-- Resulting tubes. -/
def molds : ℋ (X n → Tube) := D.draw (rail i) (D.seeds i b)

/-- Estimates for planner output.
Includes eligibility to build, Fermi geometry, and two clauses
promising success:
* `sharp`: given additional stability (trial setting versus nominal),
  seed will work even in rebuilds to get open-sky properties
  (see `Calibration` and `Flying` directory).
* `focus`: when bid icon agrees with a leg and pose, any graph
  solution has desired calibration in the planned tube (`Lens.Focus`). -/
structure Delivery : Prop where
  test : (D.test (rail i)).Shuttered
  loaded : D.Loaded (rail i) (D.seeds i b)
  fermi : (D.test (rail i)).Fermi D.p (D.molds i b)
  ann : (D.test (rail i)).AnnOK D.p (fun q => (D.plans i b q).ann)
  inc : (D.test (rail i)).IncomingOK D.p (D.ink i b)
  rotation : Ev ((D.plans i b D.p).focus.O = (D.plans i b D.p).ann.O)
  sharp {k : ℋ TxKnob} {d : ℋ ℝ} :
    Ev (‖k‖ ≤ 1) →
    K.g.Dom (b D.p - i.bid k ((i.txLeg k).before stationI) (b D.p).2.2) (shutter ^ 10) →
    K.g.Dom d shutter →
    Leg.Stable ((txWire k i.track).leg i.index) ((wire i.track).leg i.index) d →
    Sharp i (D.seeds i b D.p)
  focus {l : ℋ Leg} {inc : ℋ (Ray.Phase 3)} {Q : ℋ (X n → Fields)} :
    Ev ((b D.p).1 = icon l inc) →
    (D.test (rail i)).Graph D.p (D.molds i b) (D.ink i b) Q →
    Lens.Focused (D.plans i b D.p).focus (D.molds i b D.p) (Q D.p)
      l inc (lensPrice i.track)

end Reed

/-- Planner works; also some estimates for trial bids.
See `Photo` for finer comparisons behind the latter. -/
structure Plannable : Prop where
  works {i : ℋ Kit.Lens} {n} {D : Reed n} {b : ℋ (X n → Bid)} :
    Ev i.Ok → D.Request i b → D.Delivery i b
  label_dist {i : ℋ Kit.Lens} {k m : ℋ TxKnob} :
    Ev i.Ok → Ev (‖k‖ ≤ 1 ∧ ‖m‖ ≤ 1) →
    ordinary.Dom (i.txLabel k - i.txLabel m) ‖k - m‖
  icon_size {i : ℋ Kit.Lens} {k : ℋ TxKnob} :
    Ev i.Ok → Ev (‖k‖ ≤ 1) →
    ordinary.Dom (icon (i.txLeg k) ((i.txLeg k).before stationI)) 1
  icon_dist {i : ℋ Kit.Lens} {k m : ℋ TxKnob}
      (hk : Ev (‖k‖ ≤ 1)) (hm : Ev (‖m‖ ≤ 1)) :
    Ev i.Ok →
    ordinary.Dom
      (icon (i.txLeg k) ((i.txLeg k).before stationI) -
       icon (i.txLeg m) ((i.txLeg m).before stationI)) ‖k - m‖

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
