module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Table
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeSchedule
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarParam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.SoftDefs

/-!
# Instructions over the calendar

This fixes the format of the program used by the spectral model
(Cm4–Cm7, Co4, Ve). There will be an instruction table for each
emitting event and wire; it can depend on the field.

We also keep track of the ideal leading signal and embedding.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Param Cal Code

/-- Signal arrays through the whole calendar. -/
abbrev Arr := ℤ → Terminal → Signal

/-- Model solver allowing an additive source at all terminals.
The first argument is the physical field in replay.
We use fixed point arguments (residual sources) on these representatives
rather than right-inverse assumptions at the linearized level. -/
class RunsModel where
  solve : Hy (Fld → Arr → Arr)

/-- Data for leading aligned spectra. -/
class Pilot where
  /-- Polarization amplitude. -/
  boost : Hy ℕ
  /-- Embedding vector at a terminal (includes the amplitude). -/
  tag : Hy (ℤ → Terminal → Chan → ℂ)
  /-- Coefficients of the ideal gate response reducing to 1 on embedded inputs. -/
  joinCoeff : Hy (ℤ → Gate → Input → ℂ)
export Pilot (boost tag joinCoeff)

def embed [Pilot] : Hy (ℤ → Terminal → Spec1 → Signal) :=
  fun i t f c => tag i t c • f

class Cabinet where
  /-- Instruction keyed by sender cycle. Field argument is in reader normalization
  and centered nowhere: absolute spacetime coordinates, already windowed. -/
  instr : Hy (ℤ → Wire → Fld → Table)
export Cabinet (instr)

variable [Built]

def pulseFrame [Device] : Hy (Wire → ℕ → Frame) :=
  fun w y =>
    let z := w.src.nextY y
    { h := cal.h z
      hIn := cal.h y
      H := cal.h z ^ apσ (layout.aperture w.dst)
      HIn := fun s => cal.h y ^ liftσ (layout.aperture ⟨w.src,s⟩)
      span := cal.h z ^ (e / 2)
      d := dil z w
      ξ := shift z w }

/-- Envelope exponent for a wire ending at the given terminal. -/
def trainK : Hy (Terminal → ℕ) :=
  fun t => 2 * apM (layout.aperture t) * layout.count t

variable [Shapes]

def train : Hy (Terminal → Mask) :=
  fun t => shape (layout.aperture t) ^ layout.count t

/-- Ordinary leading instruction, for given sending and receiving cycles. -/
def lead [Pilot] : Hy (ℤ → ℤ → Wire → Table) :=
  fun i j w c a p => if p = 0 then
    (coeff w * joinCoeff i w.src a * tag j w.dst c) • train w.dst else 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec
