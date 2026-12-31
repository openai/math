module

public import OAI.MathematicalPhysics.NavierStokes.Periodization.CompactCell
public import OAI.Analysis.VectorCalculus.Identities

/-!
# The unforced classical problem on a periodic slab

Velocity is continuous up to the endpoints. The pressure, time
derivative and smoothness assumptions are all on the open interval.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.Periodization

open Set

open Function
open scoped ContDiff

/-- A classical solution on the closed time interval [0, T], represented
by periodic functions on the covering space. -/
structure SolvesPeriodically (Γ : AddSubgroup R3) (ν T : ℝ) (a : R3 → R3)
    (u : ℝ → R3 → R3) (p : ℝ → R3 → ℝ) : Prop where
  init : u 0 = a
  cont : ContinuousOn (uncurry u) (Icc 0 T ×ˢ univ)
  smooth : ContDiffOn ℝ ∞ (uncurry u) (Ioo 0 T ×ˢ univ)
  smooth_p : ContDiffOn ℝ ∞ (uncurry p) (Ioo 0 T ×ˢ univ)
  periodic : ∀ t ∈ Icc 0 T, ∀ g : Γ, Periodic (u t) (g : R3)
  periodic_p : ∀ t ∈ Ioo 0 T, ∀ g : Γ, Periodic (p t) (g : R3)
  solenoidal : ∀ t ∈ Ioo 0 T, ∀ x, coordDivergence (u t) x = 0
  equation : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => u s x)
    (ν • coordLaplacian (u t) x - advect (u t) (u t) x - grad (p t) x) t

end OAI.MathematicalPhysics.NavierStokes.Periodization
