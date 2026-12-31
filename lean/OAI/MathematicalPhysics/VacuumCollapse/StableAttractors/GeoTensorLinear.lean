module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv

/-!
# Linearized geometry in coordinates

Variations at a metric `g` in a direction `h`. The file `Variation` includes
verification by actual differentiation, e.g. `ric_variation`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {d : ℕ}

/-- Variation of inverse metric. -/
def Mat.dInv (g h : Mat d) : Mat d :=
  -(g.inv.mm (h.mm g.inv))

/-- Variation of metric connection. -/
def dChrist (g h : X d → Mat d) (x : X d) : Arr3 d :=
  fun k i j => ∑ l, ((g x).dInv (h x) k l *
    (pd i g x j l + pd j g x i l - pd l g x i j) / 2 +
    (g x).inv k l * (pd i h x j l + pd j h x i l - pd l h x i j) / 2)

/-- Variation of curvature with respect to connection. -/
def dCurvature (Γ H : X d → Arr3 d) (x : X d) : Arr4 d :=
  fun a b i j =>
    pd i H x a j b - pd j H x a i b +
      ∑ c, (Γ x a i c * H x c j b + H x a i c * Γ x c j b -
        Γ x a j c * H x c i b - H x a j c * Γ x c i b)

/-- Variation of Ricci tensor. -/
def dRic (g h : X d → Mat d) (x : X d) : Mat d :=
  fun i j => ∑ k, dCurvature (christ g) (dChrist g h) x k i k j

/-- Variation of scalar curvature. -/
def dScal (g h : X d → Mat d) (x : X d) : ℝ :=
  (∑ i, ∑ j, (g x).dInv (h x) i j * ric g x i j) + (g x).trace (dRic g h x)

/-- Variation of Einstein tensor. -/
def dEin (g h : X d → Mat d) (x : X d) : Mat d :=
  dRic g h x - (dScal g h x / 2) • g x - (scal g x / 2) • h x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
