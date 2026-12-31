module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.Err
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Level.Level
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Cap
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Slab
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.SlabMajor

/-!
# Pointwise budgets on errors

Prerequisite to the main compact-region estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped Matrix Matrix.Norms.Elementwise ContDiff
sb_fix_matrix
open SmoothBranching.CEFE

open SmoothBranching.Ultra

variable {d : Drum}

/-- Bound on connection and Weyl errors through `k` coordinate derivatives. -/
structure PCap (e : Err d) (z : ∀ [UIdx], d.zone.Loc) (k : ℕ) (b : Bool) (r : Hy ℝ) : Prop where
  a : Jet.PCap z k b e.a r
  w : Jet.PCap z k b e.w r

/-- Stratum with ceiling `n`: full derivatives through `n-1` everywhere
and through `n` on the outer region (through and slightly beyond the gauge
repeller, but away from photon trapping). -/
structure Tier (e : Err d) (z : ∀ [UIdx], d.zone.Loc) (n : ℕ) (b : Bool) (r : Hy ℝ) : Prop where
  all : e.PCap z (n-1) b r
  full : Ev (x z.val ≤ 0.27) → e.PCap z n b r

/-- Compact-region control of full jets initially. -/
def Seed (e : Err d) (N : ℕ) (ε : Hy ℝ) : Prop :=
  ∀ z : ∀ [UIdx], d.zone.Loc, Ev (z.val 0 = 0) → 1 ≲ x z.val →
    e.PCap z N true ε

/-- Pointwise control of the parameter and slab ℓ² control of all its
positive-order derivatives. -/
structure Param (e : Err d) (ε : Hy ℝ) (b : Bool) (t : d.Time) : Prop where
  val : ∀ z : ∀ [UIdx], d.zone.Loc, Ev (z.val 0 ≤ t.val) → ‖e.p z‖ ≲{b} ε
  slabs : Often fun k A =>
    ∀ z : ∀ [UIdx], d.zone.Loc, Ev (z.val 0 ∈ slab t.val k) →
      ∀ n i, Jet.PCap z n b (e.p.P i) (ε*A/(3 : Level).weight (z.val 0))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err
