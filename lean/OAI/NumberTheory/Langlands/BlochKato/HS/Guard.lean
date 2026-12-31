module

public import OAI.NumberTheory.Langlands.DegreesPair
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Radially compensated grid inequality

Strengthening of reserve for use in SR:41.Up. Evaluated on *one*
model (the modified one), including after the first-stage replica limit.
This version uses absolute degrees and an origin.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS

open scoped InnerProductSpace
variable {X H : Type*} [PseudoMetricSpace X] [Zero X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Guard

/-- Objective with radial tax. -/
def obj (D : DegreePair X) (a b tax : ℝ) (x z : X) : ℝ :=
  D.mix a b z - dist x z ^ 2 / 2 - tax * dist z 0 ^ 2 / 2

/-- Horizontal/vertical test, with linearized compensation at z. -/
def side (f : Concave X) (a u : ℝ) (x z p : X) : ℝ :=
  a * (f p - u * pairing z p) - dist x p ^ 2 / 2

/-- Joint test at z itself. -/
def joint (D : DegreePair X) (a b tax : ℝ) (x z : X) : ℝ :=
  D.mix a b z - tax * dist z 0 ^ 2 - dist x z ^ 2 / 2

/-- Credit. The first three corrections are axial; the last two
come from transverse energy. -/
def credit (D : DegreePair X) (w : X → H) (c u v : ℝ) (z : X) (l : H) : ℝ :=
  c - v * D.h z - u * D.v z + u*v * dist z 0 ^ 2 +
    ⟪w z, l⟫_ℝ - ‖l‖^2 * dist z 0 ^ 2 / 2

end Guard

/-- Guard estimate at all points z of bounded tax-adjusted slope. -/
def Guard (D : DegreePair X) (w : X → H) (c : ℝ) : Prop :=
  ∀ (a b u v : ℝ), 0 < a → 0 < b → 0 ≤ a*u+b*v →
  ∀ (x z : X) (e : ℝ), z ∈ D.dom → 0 ≤ e →
    (∀ y ∈ D.dom, Guard.obj D a b (a*u+b*v) x y - Guard.obj D a b (a*u+b*v) x z ≤
        e * dist z y) →
  ∀ (l : H) (p q : X), p ∈ D.h.dom → q ∈ D.v.dom →
    a*b * Guard.credit D w c u v z l ≤ Guard.joint D a b (a*u+b*v) x z -
      Guard.side D.h a u x z p - Guard.side D.v b v x z q + e^2/2

end OAI.NumberTheory.Langlands.BlochKato.HS
