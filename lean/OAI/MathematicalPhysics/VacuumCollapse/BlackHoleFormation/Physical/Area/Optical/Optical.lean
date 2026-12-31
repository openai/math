module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConnectorDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar

/-!
# Optical transport API

A local Raychaudhuri comparison used for expansion positivity: in vacuum, area growth
over a finite segment of a regular null tube implies strictly positive initial expansion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Optical

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open Set Filter
open scoped Matrix Topology ContDiff

abbrev domain := line ×ᵐ flat 2

variable {M : Mfd 4} (g : Lor M) (σ : ℝ × V 2 → M)

def col (z v : ℝ × V 2) : V 4 :=
  jac domain M σ z *ᵥ linChart domain v

def ray (z : ℝ × V 2) : V 4 := col σ z (1, 0)

/-- Gram matrix of the two spatial columns. -/
def gram (z : ℝ × V 2) : Mat 2 2 :=
  .of fun i j => bil (g.mat (σ z))
    (col σ z (0, Pi.single i 1)) (col σ z (0, Pi.single j 1))

/-- Time column is nonzero and orthogonal to all the columns (including itself). -/
def Radical (z : ℝ × V 2) : Prop :=
  ray σ z ≠ 0 ∧ ∀ v, bil (g.mat (σ z)) (ray σ z) (col σ z v) = 0

class API : Prop where
  growth {M : Mfd 4} {g : Lor M} {U : Set M} {σ : ℝ × V 2 → M} {a b : ℝ} :
    a < b → g.Regular 2 U →
    (∀ t ∈ Icc a b, σ (t, 0) ∈ U ∧ M.ricci g.mat (σ (t, 0)) = 0 ∧
      CdAt domain M 3 σ (t, 0) ∧
      (∀ᶠ z in 𝓝 (t, 0), Radical g σ z) ∧ 0 < (gram g σ (t, 0)).det) →
    gram g σ (a, 0) = 1 → 1 < (gram g σ (b, 0)).det →
    (∑ i : Fin 2, bil (g.mat (σ (a, 0))) (ray σ (a, 0))
      (M.accel g.mat (fun s => σ (a, Pi.single i s)) 0)) < 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Optical
