module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Touch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Core
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The axial projection: prolongation matrix and its test

All explicit pointwise formulas; no transpose/IBP machinery required to
dualize Killing prolongation here. `matrix` is the zeroth-order term in
a constructive stress-divergence identity. We test the invertibility of

  i η I + matrix

in Touch coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Killing

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped Matrix

abbrev Index := Fin 4
abbrev Slot := Index ⊕ Index × Index

section

variable {R : Type} [CommRing R]

/-- Zeroth-order term, acting on pairs
(vector density, contravariant two-tensor density).

* `Z`: axial field
* `A`: covariant derivative of Z (columns)
* `r`: curvature, first index up
-/
def matrix (Z : Index → R) (A : Matrix Index Index R)
    (r : Index → Index → Index → Index → R) : Matrix Slot Slot R :=
  Matrix.of fun
    | .inl j, .inl i => A j i
    | .inl j, .inr (i,c) => ∑ a, r j a c i * Z a
    | .inr (i,c), .inl j => -((if c = j then (1 : R) else 0) * Z i)
    | .inr (i,c), .inr (k,l) =>
      (if c = l then (1 : R) else 0) * A i k +
        (if i = k then (1 : R) else 0) * A c l

namespace Recipe

variable (g : Touch.GermVar → R)

def jet {n : ℕ} (w : Fin n → Index) : Matrix Index Index R :=
  Matrix.of fun i j => g (some (⟨n,w⟩,i,j))

variable [Algebra ℚ R]

/-- Recipe from Touch-adapted metric jets. At the center of normalization
the metric is self-inverse; in particular no divisions. -/
def build : Matrix Slot Slot R :=
  let u := jet g ![]
  let dg := fun i => jet g ![i]
  matrix (Pi.single 1 1) (Matrix.of fun i j => EE.christ u dg i j 1)
    (EE.riemannUp u dg (fun i j => jet g ![i,j]))

end Recipe

end

/-- Test det(η²I + C²) for C our matrix. -/
def test : Touch.Test where
  poly :=
    let C := Recipe.build (MvPolynomial.X (R := ℝ))
    (-(C*C)).charpoly.comp (Polynomial.X^2)
  monic := (Matrix.charpoly_monic _).comp (Polynomial.monic_X_pow _) (by simp)

/-- Include the axial projection test in the battery. -/
class Power [Request] [Design] [Touch.Battery] : Prop where
  test_mem : test ∈ Touch.Battery.tests

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Killing
