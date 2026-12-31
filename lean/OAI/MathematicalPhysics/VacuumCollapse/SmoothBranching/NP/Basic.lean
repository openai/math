module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius

/-!
# Coordinate conventions for incoming radiation

* `z`: regular coordinates at past infinity; future time z 0.
* `p`: extrinsic round cylinder coordinates; p 0 = −v.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

set_option autoImplicit false

@[expose] public section
noncomputable section

def cone : Set (V 4) := {z | rad (sp z) ≤ z 0}

def topTime : ℝ := 1 / 4

/-- Includes the past vertex. -/
def scri : Set (V 4) := {z | rad (sp z) = z 0 ∧ z 0 < topTime}

def inside : Set (V 4) := {z | rad (sp z) < z 0 ∧ z 0 < topTime}

def cyl : Set (V 4) := {p | rad (sp p) = 1}

/-- Angular projector on the cylinder. -/
def q (p : V 4) : Mat 3 3 := 1 - Matrix.vecMulVec (sp p) (sp p)

def ea (i : Fin 3) (p : V 4) : V 4 := tx 0 (fun j => q p j i)

def da {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (i : Fin 3) (f : V 4 → F) (p : V 4) : F :=
  fderiv ℝ f p (ea i p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
