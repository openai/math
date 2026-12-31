module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthVariation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEGeometry

/-!
# Primitive periodic metric specification (V B4)

The interface between First and Second. The low-order linearized Einstein
solvability condition is only used in this reduction for the given
period. We use a stronger input here than solving on the interior
ball assuming conservation on a larger ball: we assume solvability
for tensors conserved on the interior ball itself.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel

set_option autoImplicit false

open Cyl ER

/-- Low-order linear solvability with four rate controls. -/
def PrimitiveLin (m : CoreModel) (k : ℕ) : Prop :=
  ∀ p : TenF, COn k p (tube 1) → Periodic p m.L →
    (∀ x ∈ tube 1, divPhys (ell .inner) (m.g .inner) p x = 0) →
    ∀ v : Rates, ∃ h : TenF, COn 1000 h (tube 1) ∧ Periodic h m.L ∧
      (∀ x ∈ tube 1, linEinPhys (ell .inner) (m.g .inner) h x = p x) ∧
      linRates (m.G .inner) m.L m.mark (tensor h) = v

structure PrimitiveCore (m : CoreModel) (M count r : ℕ) (α : ℝ) : Prop where
  geometry : m.GeometryCore M count r α
  central : m.Central
  reg : m.Reg (↑(75*r/100 : ℕ))
  vacuum : ∀ x ∈ tube 1, einPhys (ell .inner) (m.g .inner) x = 0
  outer : ∃ δ > (0 : ℝ), ∀ x ∈ tube 1, -δ < gap (m.H .outer) x →
    einPhys (ell .outer) (m.g .outer) x = 0
  lin : m.PrimitiveLin (r/10)

/-- Primitive model specification. -/
abbrev Primitive (m : CoreModel) (c : Source.Config) : Prop :=
  m.PrimitiveCore c.M c.count c.r c.α

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel
