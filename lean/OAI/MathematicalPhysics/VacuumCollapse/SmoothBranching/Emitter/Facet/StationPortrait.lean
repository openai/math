module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterScreenContact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Input

/-!
# Source-rate portrait

This is a short-period packet of source tests in slope coordinates.
See Za4 and the use of source rates in Ih and the Jacobi reading.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Facet

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Slope

/-- Rate inequalities. `κ` the longitudinal rate, `a,b` the two actual
angular weights (smaller first). -/
structure Weights (κ a b : ℝ) : Prop where
  κ_pos : 0 < κ
  κ_lt : κ < 1 / 100
  pos : 0 < a
  lt : a < b
  half : b < 1 / 2

/-- Four contact rates, in decreasing order. -/
def ramp (κ a b : ℝ) : V 4 :=
  ![κ * (1 - a), κ * (1 - b), κ * b, κ * a]

def modes (P κ a b : ℝ) : V 4 := fun i =>
  Real.exp (P * ramp κ a b i)

/-- Ambient spectrum: normal, contact quotient, contact. -/
def spectrum (P κ a b : ℝ) : V 6 :=
  tx (Real.exp (P * (2 * κ - 2))) (tx (Real.exp (P * κ)) (modes P κ a b))

/-- The short tests at red, for either the limiting station or a ticket.
We test in the physical metric `g` with the seam scale frozen, so that
`g(t+P,x) = exp(-2 P) g(t,x)`. -/
structure Portrait (D : Set (V 3)) (P : ℝ) (g : MatField) (z : Z)
    (κ a b : ℝ) : Prop where
  weights : Weights κ a b
  pos : 0 < P
  window : Coord.window g P (Real.exp (-P)) = g
  stay : Stays g 0 z P (interior D)
  fixed : flow g 0 z P = z
  null : Slope.b g 0 z = 0
  rate : theta g 0 z P = Real.exp (P * (κ - 2))
  eigen (i : Fin 4) : ∃ v ∈ contact g 0 z, v ≠ 0 ∧ Dflow g 0 z P v = modes P κ a b i • v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Facet
