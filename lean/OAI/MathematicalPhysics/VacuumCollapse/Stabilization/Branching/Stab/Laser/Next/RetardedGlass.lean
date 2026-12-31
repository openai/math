module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.API
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next

/-!
# Nonfocusing phase packet certificate for exterior continuation

The `Portal` hypothesis for a varying state supplies a low-order WKB
expansion on the active layer. Here is the interface to the Laser linear
phase theory: a `Glass` (packet mask and carrier data) for the physical
linearized wave, satisfying the pointwise criterion including matching
the zeroth-order spike. We ask for control on the closed chamber and
the overlap needed near its inner rim. See V.N4.1.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.EAlg SmoothBranching.EAlg SmoothBranching.Ultra Set
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

/-- A single certificate working on all time slabs. -/
structure Deck.Crystal (d : Deck) (ω : Scale) (ξ : Hy Dial) (u : Hy State)
    (z : Hy (Phase.Glass SymIx)) (threshold : ℝ) : Prop where
  pos : 0 < threshold
  chamber {a b : Hy ℝ} {ε : ℝ} (h : Ev (a < b)) (small : ε < threshold) :
    Phase.Chamber ω (d.lc ξ u).uncurry z d.R a b d.h ε
  /-- On the shrinking side also the local certificate (bounded curvature). -/
  lit (west : d.rate ≤ 0) (x : Hy Sp) (hx : Ev (Phase.outer x ≤ d.R ∧ -1 ≤ d.h x)) :
    Phase.Lit ω (d.lc ξ u).uncurry z x
  close (x : Hy Sp) (h : Ev (Phase.outer x ≤ d.R ∧ -1 ≤ d.h x)) :
    ‖((d.lc ξ u).uncurry x).c - z.spike ω.K x - ((d.lc d.ξ d.u).uncurry x).c‖ ≺ 1

class ChamberAPI : Prop where
  crystal {d : Deck} {q b : ℕ} {ω : Scale} {ξ : Hy Dial} {u : Hy State}
    (firm : d.Firm q b) (forecast : d.Forecast W ξ u) (portal : d.Portal ω ξ u) :
    ∃ (z : Hy (Phase.Glass SymIx)) (t : ℝ), d.Crystal ω ξ u z t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next
