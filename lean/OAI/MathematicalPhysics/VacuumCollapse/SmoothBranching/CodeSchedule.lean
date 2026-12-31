module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeBuilt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Calendar.CodeCalendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPULane

/-!
# Schedule data and write indices

Logic schedules (Ve1) and print/write timing (Vg, Vi, Cr).

There is a write job at each stack & lane. Write gates are indexed additionally
by bank & slot within macro, with one separate ending wire per terminal.
The ending wire comes from a logic gate whose four inputs are provided by
separate cellular printers. Thus each job needs 4×4 payloads.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

def Code.Gate.nextY (g : Code.Gate) (y : ℕ) : ℕ :=
  if g.kind = .transfer then y + 1 else y

open Ultra

namespace CPU
open Code

/-- Stack slot and lane, deliberately *no bank*. -/
abbrev WriteId := ℕ × Lane

/-- Ending wire ID (one per write-terminal). -/
abbrev OutId := WriteId × Fin 4

abbrev Printer := OutId × Fin 4

def pens : Hy (Finset WriteId) :=
  Finset.range (Param.groups * Param.m) ×ˢ lanes Param.laneN Param.laneR

class WriterMap where
  writeGate : Hy (Bool → WriteId → Gate)
  endingWire : Hy (Bool → OutId → Wire)

export WriterMap (writeGate endingWire)

class Schedule where
  /-- Year of sender if emitting on this cycle. -/
  emit : Hy (Gate → ℤ → Option ℕ)
  /-- Inverse timing query: receiving at given cycle? If so, returns sending cycle
  and year of sender. -/
  recv : Hy (Wire → ℤ → Option (ℤ × ℕ))

export Schedule (emit recv)

/-- Structural write mapping, before timing. -/
structure WriterValid (l : Layout) (ws : Finset WriteId)
    (g : Bool → WriteId → Gate) (v : Bool → OutId → Wire)
    (r gap : ℕ) : Prop where
  mem (b) {w} : w ∈ ws → g b w ∈ l.gates
  kind (b w) : (g b w).kind = .write
  bank (b w) : (g b w).bank = b
  inj (b) : Function.Injective (g b)
  all {a} : a ∈ l.gates → a.kind = .write → ∃ w ∈ ws, g a.bank w = a
  dark (b w) : l.dark (g b w) = w.2.2.isSome
  dst (b w i) : (v b (w, i)).dst = ⟨g b w, i⟩
  src (b t) : (v b t).src.kind = .ordinary
  last (b) {w} (_hw : w ∈ ws) (i) (j) :
    l.aperture ⟨(v b (w, i)).src, j⟩ = .F
  incoming (b) {w} (_hw : w ∈ ws) (i) {p} :
    p ∈ l.wires ∧ p.dst = ⟨g b w, i⟩ ↔ p = v b (w, i)
  length (b) {w} (_hw : w ∈ ws) (i) :
    l.len (v b (w, i)) = gap + Lane.delay r w.2
  tailLen (b) {w} (_hw : w ∈ ws) (i) :
    l.tailLen ⟨g b w, i⟩ = l.ampLen + 1 + Lane.delay r w.2

class WriterOK [Built] [WriterMap] : Prop where
  std_write : Std Param.YY writeGate
  std_ending : Std Param.YY endingWire
  valid : Ev (WriterValid layout pens writeGate endingWire Param.r Param.gapAtoms)

end CPU

namespace Calendar
open CPU

variable (c : Calendar)

def pen (k : ℤ) (l : Lane) : WriteId := ((k % c.macroStacks).toNat, l)

def stackBank (k : ℤ) : Bool := bank (c.yearOfStack k)

/-- Sensing cycle, using current year slip even when crossing a swap. -/
def sense (k : ℤ) (l : Lane) : ℤ :=
  c.write k - Lane.delay c.r l * (c.slip (c.yearOfStack k) : ℤ)

/-- Ending cycle, earlier by one gap (definition of gap matches `Param.gapAtoms`). -/
def ending (k : ℤ) (l : Lane) : ℤ :=
  c.sense k l - 5 * (c.m : ℤ) * c.stackCycles (c.yearOfStack k)

end Calendar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
