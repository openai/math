module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sector.Defs
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Wall condition

Optical criterion for the model at the double (Xc2.2, Xc4). Arbitrarily
near the double are walls (levels before the double), reached by all rays
from the tube. We ask for

* the sky-to-wall-angle map to be close in derivative to `-dir`, and
  to give angular clearance at allowed directions;
* **rescaled** angular momentum small in C¹, using negative similarity
  energy as normalization.

In these last tests it suffices to work at vertex time τ = 0.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Cyl Geometry Bichar Filter

/-- A test for one wall, vertex and tolerance.
`p` is spatial momentum; `A` final angle; `J` angular momentum vector
with frequency reset (before multiplying by wall thickness scale). -/
structure WallTest (ok : Sector.Rule) (δ : ℝ) (g : Fabric) (b ε : ℝ) (x : V 3)
    (A J : V 3 → V 3) : Prop where
  hit :
    let z := ofI (tx 0 x)
    ∀ p, p ≠ 0 → ∀ t, z 0 < t →
      Through (met g) (Sector.stage b) (z 0) (sp z, p) t →
      let e := ray (met g) (z 0) (sp z, p) t
      let y := tx t e.1
      lat y = cut b →
      let ν := -(cov (met g) t e ⬝ᵥ y)
      0 < ν ∧ A p = dir e.1 ∧ crossProduct e.1 e.2 = ν • J p
  diff : ∀ p, p ≠ 0 → DifferentiableAt ℝ A p ∧ DifferentiableAt ℝ J p
  aim : ∀ p, rad p = 1 →
    ‖A p + p‖ < 0.0001 ∧ ‖fderiv ℝ (fun v => A v + dir v) p‖ < 0.0001
  impulse : ∀ p, rad p = 1 →
    (0.17 - b) * (‖J p‖ + ‖fderiv ℝ J p‖) < ε
  clearance : ∀ p, rad p = 1 → 0 ≤ ok x (-p) →
    δ < rad (A p - Sector.axis) ∧ δ < rad (A p + Sector.axis)

def Wall (rho : ℝ) (ok : Sector.Rule) (δ : ℝ) (g : Fabric) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b ∈ Ioo 0.162 0.17, 0.17 - b < ε ∧
    Sector.Cone rho (fun _ _ => 0) ∅ b g ∧
    ∀ x : V 3, rad x ≤ rho → ∃ A J, WallTest ok δ g b ε x A J

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
