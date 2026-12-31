module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.SoftDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPULane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarPlate

/-!
# Sending replay packets (Cl)

These are data classes at a cut in the CPU argument:

* Some optics of the red cusp on the calendar.
* A pulse column sends a scalar tape from a write lane. We deal with it here
  at the level of its action on a would-be tape. This is useful because we
  must *design* the scalar tapes in light of the columns. A column has both
  a nominal value and a first variation: a
  variation of optical position need not be negligible when measured in
  wavelengths.

From here we construct a field bridging (in the replay band) the low
solution from the servo at the red station to the high field from circuit
solving. The argument is as in Cl with a modification of the join:
we solve a defect equation with obstruction rather than testing amplitudes
at the final time. Thus the decaying fast amplitudes are dealt with already
when constructing the projected servo tables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Weyl

/-- A column sending a tape with components indexed by `n`. -/
abbrev Word (n : Type) := WOp EAlg.SymIx n
abbrev Shot := Word Unit
abbrev Shell := Word (Fin 2)

/-- Optical data at detuned stations. -/
class RedRead where
  /-- Aligned coordinates to Eulerian, preserving time. -/
  chart : Hy (Plate → V 4 → V 4)
  /-- Inverse. -/
  unchart : Hy (Plate → V 4 → V 4)
  /-- Spatial cutoff in aligned coordinates. -/
  cut : Hy (Plate → V 3 → ℝ)
  /-- Mixed coefficient on the ray, for normalizing the indicial operator. -/
  mixed : Hy (Plate → ℝ → ℝ)
  /-- Slow projection in instantaneous coordinates (no origin rotation). -/
  slow : Hy (Plate → ℝ → Matrix (Fin 2) EAlg.SymIx ℝ)

/-- Launch columns (Cl2.3). Stack argument = writing (source) stack;
time = absolute calendar time. Column origin = destination stack. -/
class Pulse where
  /-- Eulerian center of emission. -/
  mark : Hy (ℤ → Lane → V 4)
  /-- Nominal. -/
  nom : Hy (ℤ → Lane → ℝ → Shot)
  /-- First variation in the low field. -/
  var : Hy (ℤ → Lane → Fld →ₗ[ℝ] (ℝ → Shot))

/-- Word depth through the first-order expansion at a write. -/
@[upar_def] def pulseDepth : Hy ℕ := giant 1249

/-- Time jets on the write column. -/
@[upar_def] def pulseJets : Hy ℕ := giant 1250

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge
