module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Params
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ReductionDefs
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Cylinder coordinates for long propagation

[V] D1.2, D1.3, D2.1. Punctured coordinates `(q,y)` at one patch scale.
Use cylinder coordinates `(t,x)`; localize in a *fixed* box inside
`(-π,π)^4`. To do this despite the need for long propagation:

* Measure time against a long duration `T`.
* Use a spatial rescaling with ample room to follow rays.

Key definitions:

* `pun`: cylinder to punctured. Inverse `back`.
* `h`: null Hamiltonian in cylinder time and spatial phase.
* `transport`: Hamiltonian transport with the cylinder damping.

Typically `z : X 4` is in cylinder coordinates (time `z 0`, spatial point
`z.tail`); phase-space points are pairs `p = (z, ξ) : P`, where `ξ` is
a spatial covector in cylinder coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll

open Set
open scoped Accelerate FastAdditive

set_option autoImplicit false

abbrev P := X 4 × X 3

variable [Trial]

/-- Long duration (in asinh-time). -/
def T : ℝ := depth * Real.log freq

def q (t : ℝ) : ℝ := Real.sinh (T * t)

def iq (q' : ℝ) : ℝ := Real.arsinh q' / T

def S (t : ℝ) : ℝ := bank^2 * Real.cosh (T * t)

/-- `S'/S`. -/
def C (t : ℝ) : ℝ := T * Real.tanh (T * t)

/-- `q'/S`. -/
def c : ℝ := T / bank^2

def y (z : X 4) : X 3 := S (z 0) • z.tail

def pun (z : X 4) : X 4 := X.cons (q (z 0)) (y z)

def back (b : X 4) : X 4 :=
  let t := iq (b 0)
  X.cons t ((S t)⁻¹ • b.tail)

/-- Ratio of local spacetime scale to spatial coordinate scaling. -/
def u (z : X 4) : ℝ := len (pun z) / S (z 0)

/-- Hamiltonian (null covector with time component `-h`). -/
def h (g : Met) (p : P) : ℝ :=
  c * Ray.ham (g (pun p.1)) 0 p.2 - C (p.1 0) * (p.1.tail ⬝ᵥ p.2)

/-- Spatial Hamilton vector field, also setting time component. -/
def vh (tComp : ℝ) (H : P → ℝ) (p : P) : P :=
  (X.cons tComp (fun i => pd (.inr i) H p), fun i => -pd (.inl i.succ) H p)

def ham (g : Met) : P → P := vh 1 (h g)

/-- Transport with damping. -/
def transport (g : Met) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : P → E) (p : P) : E :=
  fderiv ℝ a p (ham g p) + C (p.1 0) • a p

def dh (g dg : Met) (p : P) : ℝ :=
  pd () (fun s : ℝ => h (g + s • dg) p) 0

/-- Linearization in `g`. -/
def dtransport (g dg : Met) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : P → E) (p : P) : E :=
  fderiv ℝ a p (vh 0 (dh g dg) p)

/-- Decay weight. -/
def w (z : X 4) : ℝ := (Real.cosh (T * z 0))⁻¹

/-- Region accommodating the propagated amplitudes and sources. -/
structure Region (z : X 4) : Prop where
  time : |z 0| ≤ 1
  space : len z.tail ≤ 1
  safe : (bank^8)⁻¹ ≤ u z

/-- Expanded region. -/
structure Large (z : X 4) : Prop where
  time : |z 0| ≤ 2.5
  space : len z.tail ≤ 2.5
  safe : (bank^10)⁻¹ ≤ u z

/-- Width in punctured time. -/
def d : ℝ := (bank^2)⁻¹

/-- Long propagation for sources uses three chunks with different
launch times. -/
inductive Chunk
  | center | right | left
  deriving DecidableEq

/-- Intervals in punctured time, to cover source patch. -/
def Chunk.over : Chunk → Set ℝ
  | .center => Icc (-(2*d)) (2*d)
  | .right => Ici d
  | .left => Iic (-d)

/-- Where transport is imposed. -/
def Chunk.working : Chunk → Set ℝ
  | .center => univ
  | .right => Ici (d/2)
  | .left => Iic (-(d/2))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll
