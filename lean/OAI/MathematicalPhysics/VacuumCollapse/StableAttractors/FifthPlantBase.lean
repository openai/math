module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthCloseCuts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthCircuitInterface

/-!
# Plant runs with external cuts

Choose the program of all oscillator cuts. Keep memories and drives as
open sockets. These cuts use the external (rather than circuit) price
on `Cuts`; at a nonexistent drive the plant ignores the value, returns zero.

Log fields `journal` are available for any Run; these include print
interactions (and all legs). The circuit inputs to the print interactions
are always the delivered traces (no cut). Log fields are raw; we apply
prices especially to traces.

The rough plant disk has room even for inputs at unit size in **circuit**
prices. Oscillator programs fixed, estimates analytic on this disk (in
powers). The LF input must meet the DAC threshold.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable [Epoch]
open scoped Classical

namespace Ep
open scoped Price
open Fifth

/-- External price minus circuit price for memory and drive cuts. -/
@[price_unfold] def derating : ℝ := qbar*s

/-- External memory/drive jack. -/
def jack : Bus.Out → Socket
  | .inl i => memSock i
  | .inr i => driveSock i

/-- Used indices correspond to actual sockets of the layout. -/
def used [Cur] : Bus.Out → Prop
  | .inl _ => True
  | .inr i => i ∈ drives

/-- Prescription for all open sockets, at circuit price. -/
def plantCuts [Cur] (W : Witness) (f : LF) (d : Cuts) (sock : Socket) : Fifth.Tape :=
  if h : ∃ i, used i ∧ sock = jack i
  then K.val ^ (-derating) • d h.choose
  else W f sock

/-- Run with open memory/drive cuts. -/
def plantRun [Cur] (W : Witness) (f : LF) (d : Cuts) : Run :=
  fire f (plantCuts W f d)

/-- Inputs to the plant disk. -/
structure PlantOK (x : ℝ) (W : ℋ Witness) (f : ℋ LF) (d : ℋ Cuts) : Prop where
  cert : Cert layout W
  cap : WorkCap x
  lf : LFGood x (0.01*b) f
  cuts : Cuts.OK x (-derating) d

end Ep

namespace Fifth.Run
open Ep

variable [Cur]

/-- Readouts in external price. -/
def reply (r : Run) : Cuts :=
  fun i => if used i then K.val ^ derating • r.give (jack i) else 0

/-- Trace delivered at a print slot by its supplying step (physical). -/
def printInput (r : Run) (k : Bool) (i : ℤ) : Feed := fun a =>
  let p := (Cell.print k i).port a
  let g := layout.get p.gate
  step r.lf g i (r.unprice g i) p.label

/-- Physical trace inputs to each step. -/
def cutData (r : Run) : CutData
  | .print k => r.printInput k
  | .gate v => r.unprice (layout.get v)

/-- Fields recorded at every cell of every step. -/
def journal (r : Run) : Cell → Page :=
  pages r.lf r.cutData

/-- Low residual contribution on this cell. -/
def residue (r : Run) (c : Cell) : ER.TenF :=
  unC (r.journal c .rem).low

end Fifth.Run

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
