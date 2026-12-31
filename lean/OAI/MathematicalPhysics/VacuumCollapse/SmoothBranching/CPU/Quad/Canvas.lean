module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalParam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.HbDesign
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.DeriveFintype

/-!
# Gate WKB canvas

See Cn (logic gates), Cs (writing). We use one polynomial calculus
for both. A `Canvas` describes polynomial phase geometry relative to
a mark. This file fixes the variables, scaling and carrier convention
for tagged polynomial expansions at these gates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Param

/-- Taylor through this order. -/
@[upar_def] def quadOrder : Hy ℕ := giant 1241

/-- Shapes in the quartic calculus. -/
def driverLvl : ℕ := 1242

/-- All fields use relative, unscaled coordinates (`X - mark`). -/
structure Canvas where
  write : Bool
  mark : SmoothBranching.V 4
  /-- Socket phase. -/
  U : Fin 4 → SmoothBranching.V 4 → ℝ
  /-- Red phase in writing. Zero in logic. -/
  V : SmoothBranching.V 4 → ℝ
  B : SmoothBranching.V 4 → ℝ
  Y : SmoothBranching.V 4 → SmoothBranching.V 2
  /-- In writing the signed sum of the four phases equals a V T through
  high order. -/
  a : ℝ

/-- Scalar polynomial variables; tags are separate. The V-phase and
reciprocal variables may vary independently even of x itself! -/
inductive Vars
  | x (i : Fin 4)
  | v
  | recip
  | angle (i : Fin 2)
  deriving DecidableEq, Fintype

/-- Share a harmonic between slots 2 and 3. Already signed. -/
def harm (ℓ : SmoothBranching.V 2) : SmoothBranching.V 4 := ![0, ℓ 0, ℓ 1, 0]

variable (w : Canvas)

def Canvas.T (x : SmoothBranching.V 4) : ℝ :=
  if w.write then w.U 0 x + w.V x * w.B x else 1

/-- Unscaled argument phase of the tag. -/
def Canvas.arg (i : Fin 4) : SmoothBranching.V 4 → ℝ :=
  if w.write ∧ i = 0 then w.T else w.U i

variable [UIdx]

def Canvas.tagPower (i : Fin 4) : ℝ :=
  if w.write then (if i = 0 then 3 * α else 0.9 * δ) else 1 - e / 4

/-- Envelope exponent strictly worse than the tag power. -/
def Canvas.blur : ℝ :=
  if w.write then 0.97 else 1 - e / 8

/-- Relative coordinate exponent. -/
def Canvas.spread : ℝ :=
  if w.write then 0.86 * δ else 1.5 * σ0

/-- Physical valuation, x still relative. The harmonic parameter ℓ can be
arbitrary of cost zero in writing; in logic take ℓ = 0. -/
def Canvas.vars (h : ℝ) (ℓ : SmoothBranching.V 2) (x : SmoothBranching.V 4) : Vars → ℝ
  | .x i => x i / h ^ w.spread
  | .v => w.V x / h ^ (0.06 : ℝ)
  | .recip => if w.write then h ^ (1.1 * δ) / w.T x else 0
  | .angle i => ℓ i

/-- Radians for the slot, already signed, including angular oscillation. -/
def Canvas.carrier (h : ℝ) (s ℓ : SmoothBranching.V 2) (i : Fin 4) (x : SmoothBranching.V 4) : ℝ :=
  (Hb.sign i * (1 + s ⬝ᵥ ℓ) / h + harm ℓ i / h ^ (3 * α)) * w.U i x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad
