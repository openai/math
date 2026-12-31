module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Staff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.Taylor

/-!
# Principal reduced symbol, in raw entry convention

Symbol data for `Tay.L`, the local differential part of the linearized
reduced Einstein operator (including gauge and an elliptic antisymmetric
extension). Always on good metrics. See also `PrincipalAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

@[expose] public section
noncomputable section

open Tay

def row (p : Slot → Mat 4) (d : Dr) : Staff :=
  Matrix.of fun i j => (p (d, j) i.1 i.2 : ℝ)

/-- Principal symbol, at metric value and normalized frequency. -/
def principal (g : Mat 4) (ξ : X 4) : Staff :=
  -(∑ i, ∑ j, (ξ i * ξ j) • row (l 0 (base g)) (.two i j))

/-- Subprincipal input in left quantization. -/
def leftSub (b g : Met) (z : Loc) : Staff :=
  Complex.I • ∑ i, z.2 i • row (l (atx b z.1) (atx g z.1)) (.one i)

/-- Sheet at metric `g`, with gauge using background `b`. -/
def linSheet (b g : Met) (z : Loc) : Sheet :=
  left (fun (x, ξ) => principal (g x) ξ) z + Sheet.sub (leftSub b g z)

/-- A symmetry test to ensure a matrix-symbol operator preserves symmetric fields. -/
def Commutes (A : Staff) : Prop :=
  ∀ i j, A i.swap j = A i j.swap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
