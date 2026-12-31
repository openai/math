module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.WP

/-!
# Flat-source perturbation

The contract here is the special case of the PEC perturbation theorem in
which we have smooth inputs, exact boundary condition, exact bottom data
(the requirement there is just to keep the guide values), and residual
flat to all orders on the bottom. This is the form of the problem passed
to local parametrices and Picard iteration.

See WP for the outer-facing theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep

set_option autoImplicit false

@[expose] public section

open scoped Extensions.Matrix

open CEFE Set Filter Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-- Prepared smooth problem. See also `Trial`. -/
structure Prepared (d : Drum) (K : Set (V 4)) (k : ℕ) (σ : Hy ℝ) (P : Hy Problem)
    (w : Hy (V 4 → State)) : Prop where
  compact : IsCompact K
  sub : K ⊆ d.tube
  pos : Ev (0 < σ)
  small : σ ≺ 1
  nice (p : Hy (V 4)) : d.Halo K p → Ev (P.Nice d p)
  α_bound : P.α ≲ 1
  c_bound : P.c ≲ 1
  a_bound (p : Hy (V 4)) : d.Halo K p → JetAt .base k 1 P.a p
  force_bound (p : Hy (V 4)) : d.Halo K p → ∀ τ : Hy ℝ, τ ≲ 1 → JetAt .base k 1 P.force (p, τ)
  shadow_bound (p : Hy (V 4)) : d.Halo K p → Ev (p ∈ d.wall) → JetAt .base k 1 P.shadow p
  bound (p : Hy (V 4)) : d.Halo K p → JetAt .base k 1 w p
  robust (p : Hy (V 4)) : d.Halo K p → Robust (P.cof w p)
  resid (p : Hy (V 4)) : d.Halo K p → JetAt .base (k-1) σ (P.resid w) p
  smooth_a (p : Hy (V 4)) : d.Halo K p → Ev (SmoothNear P.a p)
  smooth_w (p : Hy (V 4)) : d.Halo K p → Ev (SmoothNear w p)
  bc (p : Hy (V 4)) : d.Halo K p → Ev (p ∈ d.wall → P.gap d w p = 0)
  flat (x : Hy (V 3)) : d.Halo K (tx 0 x) → Ev (FlatAt (P.resid w) (tx 0 x))

/-- Exact solution near the guide. -/
structure Patched (d : Drum) (K : Set (V 4)) (k : ℕ) (σ : Hy ℝ) (P : Hy Problem)
    (w u : Hy (V 4 → State)) : Prop where
  sol (p : Hy (V 4)) : d.Halo K p → Ev (P.Sol d u p)
  bottom (x : Hy (V 3)) : d.Halo K (tx 0 x) → Ev (u (tx 0 x) = w (tx 0 x))
  close (p : Hy (V 4)) : d.Halo K p → JetAt .base k σ (fun q => u q - w q) p
  smooth (p : Hy (V 4)) : d.Halo K p → Ev (SmoothNear u p)

class Patch : Prop where
  solve {d : Drum} {K : Set (V 4)} {k : ℕ} {σ : Hy ℝ} {P : Hy Problem}
      {w : Hy (V 4 → State)} (h : Prepared d K (k+100) σ P w) :
    ∃ u : Hy (V 4 → State), Patched d K k σ P w u

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep
