module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketMemory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClosePMoves
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSensePlanner
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineEngineDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthCloseLoop

/-!
# The controller and loop coordinates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Desk

set_option autoImplicit false
public section
noncomputable section

open Fifth ER

/-!
The *gap* that the frame evolves with (on a given tentative field)
is not directly available to the controller. Using probes, the
controller can estimate the gap with a delay at most (say) B/4.
The controller can now predict its frame-minus-reset record and use
it to

* write memory periodically (with a batch delay), and
* command the actuator (with three batches delay).

All memory read errors play the role of jumps for the frame equation
in the nominal linearized interior problem.
-/

@[expose] section
variable [Epoch]

section
/-- Frame records at all epochs. -/
abbrev Feed := ℤ → FVec

/-- Unpacked controller inputs: samples and memory reads. -/
abbrev Panel := Samples × Feed

abbrev Raw := ℤ → Bus.In → ℂ

def collect (f : Raw) : Panel :=
  (fun i j k => f i (.inr (j, k)), fun i j => (f i (.inl j)).re)

variable [Cur]

/-- Batch start at or before given epoch. -/
def base (i : ℤ) : ℤ := i - i % B

def window (i : ℤ) : Finset ℤ := Finset.Ioc (base i - B) i

/-- Prediction filter. Receives one increment per epoch, and only
uses past increments back to (but not including) the start of the
previous batch. -/
def predict (g : Feed) : Feed :=
  fun i => ∑ j ∈ window i, carry (i-j) (g j)

def token (i : ℤ) := if B ∣ i then carry B else 0

/-- Write forecast into memory with a batch delay. -/
def defer (f : Feed) : Feed :=
  fun i => token i (f (i - B))

/-- Left inverse of prediction; telescoping from the previous
batch start shows it is also a right inverse. -/
def charge (f : Feed) : Feed :=
  fun i => f i - carry 1 (f (i-1)) + defer f i

/-- Gap estimates from sample pairs. -/
def reports (Y : Samples) : Feed :=
  fun i => gHat (samplePair Y i)

/-- Frame estimate from reports and memory. -/
def forecast (p : Panel) : Feed :=
  predict (reports p.1 + p.2)

/-- Command drives from the panel and write memory from a supplied frame record. -/
def commands (P : PModule) (q : Panel × Feed) (i : ℤ) : Bus.Out → ℂ :=
  let n := i - 3 * B
  Sum.elim (fun j => (defer q.2 i j : ℂ))
    (fun j => P.act j (samplePair q.1.1 n, forecast q.1 n))

/-- Final bus rule: write from the estimate itself. -/
def feedback (P : PModule) : Bus.Reply :=
  fun f => commands P (collect f, forecast (collect f))

/-- Frame record read from the cuts. -/
def reading (c : Cuts) : Feed :=
  fun i j => (busRead j (c (.inl j) i)).re

/-- Frame-minus-reset record. -/
def post (u : XState) : Feed :=
  u.F - rFrame u.h

/-- Memory readings according to true gap increments. -/
def trueRead (u : XState) : Feed :=
  charge (post u) - frameGap u.h

def mail (P : PModule) (q : Panel × Feed) : Cuts :=
  fun o i => busPack o (commands P q i o)

/-- Templates according to the state: write from the true record. -/
def ideal (P : PModule) (u : XState) : Cuts :=
  mail P ((sampleQ u.h, trueRead u), post u)

/-- Loop acceleration goes into the nominal equation, and
memory readings on *loop variables* become jumps. -/
def request (M : Machine) (x : Desk) : XState :=
  (M.noise 0 + x.1, reading x.2, 0)

def issued (P : PModule) (x : Desk) (u : XState) : Desk :=
  (u.h, x.2 + ideal P u)

/-- Roll out actual inputs. -/
def roll (P : PModule) (M : Machine) (x : Desk) : Desk :=
  issued P x (respond (request M x))

/-- Reconstruct the state. -/
def rewind (d : Desk) : XState :=
  (d.1, predict (frameGap d.1 + reading d.2) + rFrame d.1, scaleCoeff d.1)

/-- Back to loop variables. -/
def unroll (P : PModule) (M : Machine) (d : Desk) : Desk :=
  let u := rewind d
  ((nominal u).h - M.noise 0, d.2 - ideal P u)

end

/-- Loop inventory: drives, scores, and the jumps that the engine
will need to accommodate. -/
structure Bank (x u : ℝ) (c : ℋ Cuts) : Prop where
  cuts : Cuts.Paid x (u-1e5) c
  jumps (i : ℋ ℤ) : K.Bd (-u - 0.10) (reading c i)
  drive (j : ℋ Spout) (i : ℋ ℤ) : K.TrPays (u+2e4) (c (.inr j) i)

/-- Unit ball in loop variables. -/
structure UnitLoop (x : ℝ) (z : ℋ Desk) : Prop where
  accel : accGood x z.1
  inventory : Bank x uBudget z.2

/-- Machine with our final programming. -/
abbrev Finalist (P : ℋ PModule) (M : ℋ Machine) : Prop :=
  Machine.Programmed M (raster (albumQ + P.album)) (feedback P)

/-- Effect of commanding the two emissions, using the actual controller.
This contract isolates the field-level comparison (metrics, settings,
interference, shortfall, reset sensor pricing) from circuit bookkeeping.
In its sharp test:

* the inventory is paid for and carries the commands for an accurate
  frame estimate;
* the response field has the clean and detector estimates;
* the conclusion compares acceleration to the target residual, and
  compares returns to bus templates on samples very close to the ideal
  ones. -/
structure Quality (P : ℋ PModule) (M : ℋ Machine)
    (W : ℋ (Desk → Desk)) : Prop where
  rough {x : ℝ} : Closing x → Dressing W x
  cuts : Ev (∀ d, (W d).2 = d.2)
  test {x : ℝ} {h : ℋ TenF} {F est : ℋ Feed} {c : ℋ Cuts} :
    Closing x → (workV 20).Band root x (-uBudget + 0.061) h →
    HasSlow (K.val ^ (uBudget - 0.061) • h) →
    Delivery h F est → Carries P.act h est c.lowDrive →
    Cuts.Paid x (uBudget - 10^7) c →
    DeliveryAccuracy
      (law.F (gStar + h) - M.noise h - deliveryTarget h F - M.residual (W (h, c))) ∧
    ∃ Y : ℋ Samples,
      (∀ i : ℋ ℤ, K.Bd (-uBudget - 0.09*b) (Y i - sampleQ h i)) ∧
      Cuts.Paid x (uBudget + 10^5)
        (M.reply (W (h, c)) - returnTpl (feedback P) c Y)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Desk
