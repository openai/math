module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Workshop
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Digital
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CLSpec

/-!
# Protected ticks (§CG): specification

## Bottom ticks for the masking compiler

After designing the digital program, the input for the masking
estimates is a Hamiltonian log for a single tick. This file specifies
those logs and the tracking of actual passages.

We work uniformly over **all** valid states of the bottom machine.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open NC Filter Cal Mask Mech
open scoped FastCore
variable {ι : Type} {D : Dim} {K : ℕ} {l : Filter ι}

namespace Mask

variable {A : Type} (B : ι → Mealy K A)

/-- Emission at a call. -/
abbrev emits (x : ι × State) := (B x.1).emit x.2

/-- Next call. -/
abbrev nextCall (x : ι × State) : ι × State := (x.1, (B x.1).step x.2)

end Mask

/-- Reindex the calibration model for uniformity over calls. -/
abbrev Cal.Model.calls {A : Type} (M : Model D l) (B : ι → Mealy K A) :
    Model D (Mask.calls l B) :=
  M.reindex calls_fst

namespace CG

/-- Exact locality of a log, tested at points: additive decomposition
with small support, on each pointer slice. The log is already indexed
by the machine call (pointer and stored bits). -/
def Local {A : Type} (B : ι → Mealy K A) (w : ℕ) (H : NHam D (calls l B)) : Prop :=
  ∀ᶠ z in (ADom.local l D.nbDom).filter,
    (B z.1).Local w (fun s => PolyHam.pt (z.1, s) z.2 H)

/-- Bottom logs, with cost allowance per tick, and ports for arrival and
departure. Ports are functions into the physical phase space. -/
structure Bottom (D : Dim) (l : Filter ι) (B : ι → Mealy K (Cmd D.d)) where
  H : NHam D (calls l B)
  cost : ι → ℝ
  src : ι × State → D.NPhase → D.State
  arrived : ι × State → D.NPhase → D.State

namespace Bottom
variable {B : ι → Mealy K (Cmd D.d)}

/-- Model tick map: first the error flow, then the command. -/
def map (b : Bottom D l B) (M : Model D l) (η : ι → ℝ) :
    LGEnd (calls l B) D.phaseDom :=
  ((M.calls B).nom (η ∘ Prod.fst) (emits B) * (M.calls B).exp b.H).val

structure Good (C : Ctx ι) (k : Knobs) (M : Model D C.l) (b : Bottom D C.l B) : Prop where
  tick : (M.calls B).Tick 1 b.H
  mark : (M.calls B).Mark 1 b.H
  deg : b.H.totalDegree ≤ k.ord 12500
  sparse : Local B (k.ord 28300 * k.K) b.H
  pred (v) : GPred (callCtx C B) (k.lo 26000) (k.hi 26000) (b.H.coeff v)
  nonneg : ∀ᶠ i in C.l, 0 ≤ b.cost i
  glue : ∀ᶠ z in (ADom.local (calls C.l B) D.phaseDom).filter,
    emits B z.1 ≠ Cmd.hatch → b.src z.1 z.2 = b.arrived z.1 z.2
  shadows : Shadows (M.bench (k.qPhys ∘ C.n) ∘ Prod.fst) (fun _ => true) (b.cost ∘ Prod.fst)
    b.src (b.arrived ∘ nextCall B)
    (fun z => scaleL (C.n z.1) ^ (-k.tick)) (b.map M (k.eta ∘ C.n))

end Bottom
end CG
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Protected-tick compiler: main spec (Block CG)

From a logical program, compile a bottom packet program (with its
controller data). Given corresponding bottom logs we then have the
shared letters. Instead of quantifying only over the trajectory of
the program, we give the simulation statement at any state with
the indicated emission trace. This includes in particular the
pattern prepared by the sequencer of Block CL.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open NC Filter Cal Mech Mask
open scoped FastCore

variable {ι : Type} {D : Dim} {l : Filter ι}

namespace CG

structure Simulation (D : Dim) (l : Filter ι) where
  letters : Letters D l
  /-- Where and how to get the port at each logical program state. -/
  word : ι → ℕ → State
  bend : ι → ℕ → D.NPhase → D.NPhase
  /-- Ingress frame at bottom hatch. -/
  enter : (LGEnd l D.phaseDom)ˣ
  /-- Egress frame at bottom hatch. -/
  leave : (LGEnd l D.phaseDom)ˣ

/-- The port. -/
def Simulation.port (s : Simulation D l) (arrived : ι × State → D.NPhase → D.State)
    (i : ι) (x : ℕ) :=
  arrived (i, s.word i x) ∘ s.bend i x

/-- Bottom machine from controller. -/
abbrev machine (k : Knobs) (n : ι → ℕ) {d : ℕ} (c : ι → Controller (Cmd d))
    (i : ι) :=
  (c i).machine k (n i) Cmd.blank

structure FrameGood (C : Ctx ι) (k : Knobs) (M : Model D C.l)
    (F : (LGEnd C.l D.phaseDom)ˣ) : Prop where
  gauge : M.Gauge F
  pred : GPred C (k.lo 24500) (k.hi 24500) F.val.toG

structure Simulation.Good (C : Ctx ι) (k : Knobs) (M : Model D C.l)
    (R : ι → Recurrent (Cmd D.d)) (c : ι → Controller (Cmd D.d))
    (b : Bottom D C.l (machine k C.n c)) (s : Simulation D C.l) : Prop where
  letters : s.letters.Good C k M
  len : ∀ᶠ i in C.l, s.letters.m i = k.frameLen (C.n i) * (c i).journal.len
  station (x : ι → ℕ) (fits : ∀ᶠ i in C.l, (x i).size ≤ ⌈k.mem * C.n i⌉₊) :
    (∀ᶠ i in C.l, (machine k C.n c i).Valid (s.word i (x i))) ∧
      ∃ g, M.Gauge g ∧ g.val.Rep (fun i => s.bend i (x i))
  shadows : ∀ ⦃κ : Type⦄ ⦃u : Filter κ⦄ ⦃p : κ → ι⦄ (h : Tendsto p u C.l)
    (a : Letter D.d) (x y : κ → ℕ),
    (∀ᶠ j in u,
      let n := C.n (p j)
      (x j).size ≤ ⌈k.mem * n⌉₊ ∧
      (R (p j)).Trace (x j) (k.frame n Cmd.blank (.letter a)) (y j)) →
    Shadows (M.bench (k.qPhys ∘ C.n) ∘ p) (fun _ => true)
      (fun j => s.letters.m (p j) * b.cost (p j))
      (fun j => s.port b.arrived (p j) (x j)) (fun j => s.port b.arrived (p j) (y j))
      (fun j => scaleL (C.n (p j)) ^ (-k.letter))
      ((s.letters.map M (k.eta ∘ C.n) a).reidx h)
  enter : FrameGood C k M s.enter
  leave : FrameGood C k M s.leave
  ingress : Shadows (M.bench (k.qPhys ∘ C.n)) (fun _ => true)
    (fun i => s.letters.m i * b.cost i)
    (fun i => let j := (c i).journal; b.src (i, j.snap j.last) ∘ s.enter.val.rep i)
    (fun i => s.port b.arrived i ((R i).fwd 0))
    (fun i => scaleL (C.n i) ^ (-k.letter))
    (1 : LGEnd C.l D.phaseDom)
  egress : Shadows (M.bench (k.qPhys ∘ C.n)) (fun _ => false)
    (fun i => s.letters.m i * b.cost i)
    (fun i => s.port b.arrived i 0)
    (fun i => let j := (c i).journal; b.arrived (i, j.snap j.first) ∘ s.leave.val.rep i)
    (fun i => scaleL (C.n i) ^ (-k.letter))
    (1 : LGEnd C.l D.phaseDom)

/-- Simulation guarantee of a compiled program. -/
def Works (D : Dim) (C : Ctx ι) (k : Knobs)
    (R : ι → Recurrent (Cmd D.d)) (c : ι → Controller (Cmd D.d)) : Prop :=
  ∀ (M : Model D C.l), M.Accurate C k →
    ∀ b : Bottom D C.l (machine k C.n c), b.Good C k M →
      ∃ s, Simulation.Good C k M R c b s

/-- Protected-tick compiler theorem. -/
def Contract : Prop :=
  ∀ D : Dim, ∀ᶠ k in hierarchy,
    ∀ {ι : Type} (C : Ctx ι) (R : ι → Recurrent (Cmd D.d)),
      Input C k Cmd.hatch R →
        ∃ c, Output C k Cmd.blank Cmd.hatch c ∧
          ∀ ⦃κ : Type⦄ ⦃C' : Ctx κ⦄ ⦃p : κ → ι⦄, Ext C C' p →
            Works D C' k (R ∘ p) (c ∘ p)

end CG
end OAI.MathematicalPhysics.NewtonianGravity.Three
