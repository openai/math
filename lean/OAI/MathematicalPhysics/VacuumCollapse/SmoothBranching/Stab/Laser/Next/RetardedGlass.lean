module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Phase.API

/-!
# Nonfocusing phase packet certificate for exterior continuation

The `Portal` hypothesis for a varying state supplies a low-order WKB
expansion on the active layer. Here is the interface to the Laser linear
phase theory: a `Glass` (packet mask and carrier data) for the physical
linearized wave, satisfying the pointwise criterion including matching
the zeroth-order spike. We ask for control on the closed chamber and
the overlap needed near its inner rim. See V.N4.1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open EAlg Ultra Set
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-- A single certificate working on all time slabs. -/
structure Deck.Crystal (d : Deck) (ω : Scale) (ξ : Hy Dial) (u : Hy State)
    (z : Hy (Phase.Glass SymIx)) (age : Hy Scalar) : Prop where
  chamber {a b : Hy ℝ} (h : Ev (a < b)) :
    Phase.Chamber ω (d.lc ξ u).uncurry z d.R a b d.h age
  close (x : Hy Sp) (h : Ev (Phase.outer x ≤ d.R ∧ -1 ≤ d.h x)) :
    ‖((d.lc ξ u).uncurry x).c - z.spike ω.K x - ((d.lc d.ξ d.u).uncurry x).c‖ ≺ 1

class ChamberAPI : Prop where
  crystal {d : Deck} {q b : ℕ} {ω : Scale} {ξ : Hy Dial} {u : Hy State}
    (firm : d.Firm q b) (forecast : d.Forecast W ξ u) (portal : d.Portal ω ξ u) :
    ∃ (z : Hy (Phase.Glass SymIx)) (age : Hy Scalar), d.Crystal ω ξ u z age

lemma Deck.Crystal.lit {d : Deck} {ω : Scale} {ξ : Hy Dial} {u : Hy State}
    {z : Hy (Phase.Glass SymIx)} {age : Hy Scalar} (c : d.Crystal ω ξ u z age)
    (x : Hy Sp) (hx : Ev (Phase.outer x ≤ d.R ∧ -1 ≤ d.h x)) :
    Phase.Lit ω (d.lc ξ u).uncurry z x :=
  (c.chamber (.of_forall (lt_add_one (x 0)))).lit x
    (hx.mono fun h =>
      ⟨⟨⟨le_rfl, le_trans (lt_add_one _).le (lt_add_one _).le⟩, h.1⟩, h.2⟩)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next
