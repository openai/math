module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Regular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Defs

/-!
# Smooth dependence of the CSS Euler stress term in families

The gas renderer acts on the signed *brightness* (degree-2 profile)
as opposed to its square root. State the two joint regularity results we
will need on the CSS slice (both for the linear and for the nonlinear
steering arguments); only a finite loss matters here.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Render Render.Gas Damping

structure SmoothGasLevel (k n : ℕ) : Prop where
  stress {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      {x : P → Seed} {p : P} (hx : SeedAt 2 n x p) (h : Gentle n (x p).1) :
    RegAt k (fun a => stressField (x a).1 (x a).2) p
  dStress {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      {x y : P → Seed} {p : P} (hx : SeedAt 2 n x p) (hy : SeedAt 2 n y p)
      (h : Gentle n (x p).1) :
    RegAt k (fun a => Gas.dStress (x a).1 (x a).2 (y a).1 (y a).2) p

class SmoothGas : Prop where
  exists_order (k : ℕ) : ∃ n ≥ k, SmoothGasLevel k n

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
