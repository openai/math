module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutReel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonTubePlanner
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch.Dot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverInterface
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCK
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneMessage

/-!
# Uncut construction (EUncut): deterministic choices

Trial construction in the closing argument. Given
* tuning parameters,
* an aligned slow draft,

make an internal, deterministic choice of all the ribbon fields (including
optical design), and read off the coupled residual. Then choose an internal
family of drafts, one per tuning parameter, that kills this residual to
negligible size. This last choice is at epoch level (`Classical.epsilon`, on
sequences of maps; justified later by iteration, countable saturation and
uniformization).

Implementation behind `Fields`, `Drafts`, `Tapes`: these name data
from this construction but don't make the choices available for unfolding.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ribbon ER Wedge
variable [Epoch]

section
variable [Cur]

/-! ## Solve a plotted test -/

/-- Internal selector call for the tube at lens `l`: solve the fast equations
(in this case with parameters). Need good inputs at every parameter in `s`. -/
def record (l : Kit.Lens) (R : ℝ) {n : ℕ} (pc : ℝ → X n)
    (s : Set (X n)) (tube : X n → Tube) (inc : X n → Incoming) :
    X n → Fields :=
  let c := album l
  Ribbon.selector K (X n) c.s R c.hi (Shutter.T c.s.r c.s.ℓ) (fun t => pc (t + c.center))
    s tube inc

/-! ## Fixed point trial given a slow draft -/

/-- Reference for extension. In still chart. -/
def ref : TenF :=
  ER.pack ∘ stationI ∘ still.chart

/-- Extend the host correction to ambient, at low orders, by a periodic
stable operation on the wedge. Used e.g. for the optics at the waist. -/
def full (x : Draft) : TenF :=
  ref + ckExtend (drum 100).wedge Set.univ rimDelta rimDelta (x.host - ref)

/-- Resulting Eulerian extension. -/
def globalHost (x : Draft) : TenF := full x ∘ x.back

/-- Loom given to the planner. The tubes themselves do not need the
extension, nor the smoothing used to initialize optics. -/
def loom (x : Draft) : Loom where
  G := x.lab
  a := baseLoom.a
  pose t := (x.frame t).1

/-- Gauge lift from axis data at the start of this ribbon. -/
def lift (x : Draft) (l : Kit.Lens) : Four ℂ :=
  let t := (album l).s.lo + l.t
  Stitch.Dot.lift (x.rem (X.cons t Cyl.focus), x.slots t)

variable (k : Knob) (x : Draft) (l : Kit.Lens)

/-- Offer to the planner; uses optics on the smoothed host. -/
def bid : Bid :=
  l.bid k.1 ((l.txLeg k.1).before (tensor (narrow (globalHost x)))) (lift x l)

def plan : Planner :=
  l.plan (loom x) (bid k x l)

def seed : Seed := (plan k x l).seed

def tube : Tube := (rail l).build (loom x) (seed k x l)

def inc : Incoming := l.impress (loom x) (bid k x l)

/-- Selected fields on this ribbon (use `record` with no parameters). -/
def fields : Fields :=
  record l RI 1 {(0 : X 0)} (fun _ => tube k x l) (fun _ => inc k x l) 0

/-- Assembled wave contribution, in lab. -/
def waves : TenF := album.waves (tube k x) (fields k x) 0

/-- Aligned; tapered at the tube edges. -/
def noise : TenF := album.noise (tube k x) (fields k x) ∘ x.chart

/-- Target of the iteration: aligned slow acceleration plus assembled noise. -/
def residual : TenF := x.acc + noise k x

end

/-! ## Nonlinear selection -/

/-- Budget H^{-a}. -/
def ε (a : ℝ) : ℋ ℝ := H.val ^ (-a)

abbrev spool := roll RI

/-- Slow force of size H^{-a}. -/
def Error (a : ℝ) (f : ℋ TenF) := spool.Force (fun _ => ε a) f

abbrev GoodKnob (k : ℋ Knob) := Ev (‖k‖ ≤ 1)

/-- A specified periodic draft *and* regular part close to station. -/
structure Trial (x : ℋ Draft) (B : ℋ TenF) : Prop where
  aligned : Ev x.Aligned
  periodic : Ev x.Periodic
  part : Ev (Cyl.Periodic B Δ)
  close : spool.Tiny (fun _ => ε 0.60) (x - still) (B - stillPart)

abbrev Family [Cur] := Knob → Cfg cfg × TenF

/-- The desired internal assignment works for all admissible knobs. -/
def Successful (y : ℋ Family) : Prop :=
  ∀ k : ℋ Knob, GoodKnob k →
    let x : ℋ Draft := ((y k).1, msgOn k)
    Trial x (y k).2 ∧ ∀ a, Error a (residual k x)

/-- Commit to one assignment (before showing existence). -/
def chosen : ℋ Family :=
  Classical.epsilon (α := ℋ Family) Successful

/-- Draft of that choice, with prescribed message. -/
def draft : ℋ (Knob → Draft) :=
  fun k => ((chosen k).1, msgOn k)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio
