module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeTiming
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Cabinet

/-!
# Spectral calendar operation (Ve)

The model equation with source is

`f = update n f + source`.

Here `n` has **physical** normalization. Each send picks its localized reader
field, dividing by target-bank wavelength. The table dependence on this
reader is polynomial. The table on an ordinary wire at zero reader has a
prescribed principal term. On a sensor wire the entire table is attenuated;
its first signal will be specified separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Param Cal Code

variable [Built] [Device]

/-- Reader normalization keyed on the sending event. -/
def wireReader : Hy (Wire → ℤ → ℕ → Fld →ₗ[ℝ] Fld) :=
  fun w i y => wireRead (cal.h (w.src.nextY y)) (cal.time i) (cal.time (arrive w i y))

variable [Cabinet]

/-- Table as a function of the physical field. -/
def patch : Hy (Wire → ℤ → ℕ → Fld → Table) :=
  fun w i y n => instr i w (wireReader w i y n)

/-- One term in the update, keyed by sending event. -/
def shot : Hy (Wire → ℤ → ℕ → Fld → (Fin 4 → Signal) → Signal) :=
  fun w i y n => play (pulseFrame w y) (patch w i y n)

variable [Schedule]

/-- One term in the update, keyed by receiving cycle. -/
def line : Hy (Wire → ℤ → Fld → Arr → Signal) :=
  fun w j n f => match recv w j with
    | none => 0
    | some (i,y) => shot w i y n (fun r => f i ⟨w.src,r⟩)

/-- Sum of all enabled incoming contributions. -/
def update : Hy (Fld → Arr → Arr) :=
  fun n f j t => ∑ w ∈ layout.wires with w.dst = t, line w j n f

variable [Shapes] [Pilot]

/-- Specification of instruction behavior for an enabled send. -/
class CabinetOK : Prop where
  unit [Scale] {w : Hy Wire} {i : Hy ℤ} {y : Hy ℕ} :
    Send w i y → ∀ {m : Hy Fld}, ReadCost 0 m →
    TableOK (trainK w.dst) 0 (instr i w m)
  poly [Scale] {w : Hy Wire} {i : Hy ℤ} {y : Hy ℕ} :
    Send w i y → ReadPoly (instr i w)
  ordinary [Scale] {w : Hy Wire} {i : Hy ℤ} {y : Hy ℕ} :
    Send w i y → Ev (layout.sensed w.dst = false) →
    TableOK (trainK w.dst) (0.8 * ι)
      (instr i w 0 - lead i (arrive w i y) w)
  dark [Scale] {w : Hy Wire} {i : Hy ℤ} {y : Hy ℕ} :
    Send w i y → Ev (layout.sensed w.dst = true) →
    ∀ {m : Hy Fld}, ReadCost 0 m →
    TableOK (trainK w.dst) ι (instr i w m)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec
