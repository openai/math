module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Seal

/-!
# The AF positivity test, interface

This is for the positivity step in the proof of Fast estimates at the Schwarzschild
scale of the passage solver for the reflecting exterior (AdS manuscript, gsoft).

In Cartesian isotropic coordinates we use a **Kelvin comparison** in this step.
By conformal splitting, after using the scalar constraint, we can test the spatial
energy as the difference of two *flat* energies, one in the inverted metric.
The inequality hypothesis here on such tests is after that (exact) split. This
version means the positivity lemma itself needs no GR dependencies for variations
of curvature.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Mass

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Filter MeasureTheory Topology Ultra
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

def far : Set X3 := {x | 1.85 < rad x}
def punctured : Set X3 := {0}ᶜ

/-- Kelvin factor, positive on punctured space. -/
def q (x : X3) : ℝ := 1 / (2 * rad x)

/-- From spatial metric variation at Schwarzschild to one at δ. -/
def strip (u : FieldPair) (x : X3) : M3 := ((ψ x)^4)⁻¹ • (u x).1

/-- Lie derivative of f⁴δ divided by f⁴. -/
def strainFlat (f : X3 → ℝ) (Y : X3 → X3) (x : X3) : M3 :=
  Matrix.of (fun i j => D Y x i j + D Y x j i) +
    (4 * ((Y x ⬝ᵥ D f x) / f x)) • (1 : M3)

/-- Flat-metric Hessian of the negative Einstein–Hilbert integral.
The base metric is f⁴δ (f=1 or f=q); variation f⁴v.
Written in a square-completed form after integration by parts. -/
def flatEnergy (f : X3 → ℝ) (v : X3 → M3) : ℝ :=
  ∫ x,
    let a := (f x)⁻¹ • D f x
    let T := fun y => tf (v y)
    let A := D T x
    let d : X3 := fun j => ∑ i, A i i j
    let b := (T x).mulVec a
    let p := D (fun y => (v y).trace / 3) x - (2:ℝ)⁻¹ • d - (3:ℝ) • b
    f x ^ 2 * ((∑ k, mdot (A k) (A k)) / 2 +
      (b ⬝ᵥ b) - 3 * (d ⬝ᵥ d) / 4 - (d ⬝ᵥ b) - (p ⬝ᵥ p))

/-- Momentum contribution (Schwarzschild).
N ψ² = 1-q² on far. -/
def kinetic (u : FieldPair) : ℝ :=
  ∫ x, 2 * (1 - q x ^ 2) * (mdot (u x).2 (u x).2 - (u x).2.trace ^ 2 / 2)

/-- Linearized momentum constraint action on the shift X. -/
def shift (u : FieldPair) (X : X3 → X3) : ℝ :=
  ∫ x, ψ x ^ 4 * mdot (u x).2 (strainFlat ψ X x)

/-- Test value: minus the constraint variation with smearing ξ
(physical scalar ξ₀/ψ) added to the full Hessian value,
rewritten with Kelvin splitting.

* u: smooth compact far.
* ξ: smooth compact punctured.
* Y: smooth compact anywhere.
* Z: smooth compact punctured. -/
def value (u : FieldPair) (ξ : Smearing) (Y Z : X3 → X3) : ℝ :=
  flatEnergy 1 (fun x => strip u x - (ξ x).1 • (1 : M3) + strainFlat 1 Y x) -
  flatEnergy q (fun x => strip u x + ((ξ x).1 / q x) • (1 : M3) + strainFlat q Z x) +
  kinetic u - shift u (fun x => (ξ x).2)

/-- No positive energy at leading order (in this family of tests). -/
def Quiet (u : Hy FieldPair) : Prop :=
  ∀ (ξ : Hy Smearing) (Y Z : Hy (X3 → X3)),
    Ev (Test punctured ξ) →
    Ev (Test Set.univ Y) →
    Ev (Test punctured Z) →
    (‖(hCore 0).ι ξ‖ ≲ 1) →
    (max (value u ξ Y Z) 0 ≺ 1)

/-- The AF positivity test in Kelvin form. Same conclusion as Fast. -/
class Theory : Prop where
  positivity (u : Hy FieldPair) (y : Hy Smearing) :
    Ev (PairTest far u) → Ev (Test {x | rad x < 3} y) →
    (‖(yCore 0).ι u‖ ≲ 1) →
    (cost 0 y ≲ 1) →
    (penaltyRaw 0 u u ≺ 1) →
    (ltwo (gauge 0 u - elliptic 0 y) ≺ 1) →
    (‖moments y‖ ≺ 1) →
    Quiet u →
    (inside2 0 y ≺ 1) ∧ ((cost 0 y ≺ 1) → (‖(yCore 0).ι u‖ ≺ 1))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Mass
