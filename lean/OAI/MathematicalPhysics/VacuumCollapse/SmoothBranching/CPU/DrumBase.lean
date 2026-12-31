module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.SoftDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.WaveJet

/-!
# The actual equation drum

Here we give the data against which the autonomous solve is to be performed.
The physical metric field (in shrinking wave variables) and equation correspond
to `Fld` and `accel`. The data embody the actual station hardware, calibration
and calendar, but those are not needed for many of the operations on fields.
See Ca2, Vb–c.

The drum contains the reference field `U_d`, not smooth, **not**
a solution. We use a low pass plus displacement `n` to generate
the background `Z n` of the high solve (and its replay comparison).
It is important that this field is rather low frequency, and only tests
in the chamber matter when using its jets. The `lc n` linear wave
coefficient is a **local** linearization there, i.e. it differentiates
the equation with environment held fixed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Ultra Param EAlg WJ
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Environment data for evaluating the local reduced operator. -/
abbrev Ambient := Jet1 PDE.Ein.Settings × Jet1 (V 4) × Ten ℝ × ℝ

/-- Environment together with full metric-variable jet. -/
abbrev State := Ambient × Jet2 (Ten ℝ)

/-- Reference field, environment, acceleration residual, and local
linearization, before regularizing or restricting to any chamber. -/
class Drum where
  U_d : Hy Fld
  env : Hy (Fld → V 4 → Ambient)
  accel : Hy (Fld → Fld)
  lin : Hy (Fld → V 4 → LC SymIx ℝ)

export Drum (U_d env accel lin)

def state [Drum] : Hy (Fld → V 4 → State) :=
  fun f x ↦ (env f x, j2 f x)

variable [Clock]

/-- Displacement-ball cost exponent. -/
@[upar_def] def nCost : Hy ℝ := (A : ℝ) - 100

/-- Allowed displacement field for the background during high solver operations. -/
def ValidN (n : Hy Fld) :=
  Ch b0 nCost n ∧ DiskJet health 0 nCost n

variable [Drum]

/-- Smooth baseline. -/
def Z₀ : Hy Fld := low b0 U_d

def Z : Hy (Fld → Fld) := fun n ↦ Z₀ + n

def lc : Hy (Fld → V 4 → LC SymIx ℝ) := fun n ↦ full (lin (Z n))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
