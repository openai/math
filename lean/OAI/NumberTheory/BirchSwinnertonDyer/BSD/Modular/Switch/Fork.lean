module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Brief.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Big
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Weak
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Palette
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Lights
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Turn.Travel

/-!
# The switching alternative

If E is an elliptic curve in short Weierstrass form that fails both
large-image tests, [`exceptional`](Frame.lean) puts E on the short list. For each entry, [`Brief.ShortList.lit`](Palette.lean)
constructs a nonconstant point using torsion coordinates. Applying this
construction over the modular function field gives
[weak modularity](Lights.lean), the last alternative of `either`.

The second theorem, `rotate`, gives a curve D with large image at 3
and a Galois-equivariant isomorphism from E[5] to D[5]. At any finite
set of primes we can require its coefficients to be arbitrarily close
to those of E. See
[`Turn.switch`](Turn/Travel.lean) for the family and specialization.

The Diophantine argument follows prior Lean mathematics in
`OAI.NumberTheory.RankCircuits.XL.EC`, especially `Luminous` and `Chest`
for the list. [Flex](Flex.lean) gives the sources for the classification,
[Palette](Palette.lean) for the nonconstant points, and
[Travel](Turn/Travel.lean) for switching. The tactic name
`kron_ideal` in `Jasper` suggested the Kronecker step in
[`splash`](Solver/Tactic.lean).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common

namespace BSD.Modular.Switch

theorem either (E : Brief ℚ) :
    Big E.ec ⟨3,by decide⟩ ∨ Big E.ec ⟨5,by decide⟩ ∨ Weak E.ec := by
  refine or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun k => ?_
  exact Brief.Lit.weak (exceptional h k).lit

theorem rotate (E : Brief ℚ) (S : Finset Nat.Primes) (ε : Nat.Primes → ℝ)
    (h : ∀ q ∈ S, 0 < ε q) :
    ∃ D : Brief ℚ, Congruent E.ec D.ec ⟨5,by decide⟩ ∧ Big D.ec ⟨3,by decide⟩ ∧
      ∀ q ∈ S, ‖(E.a : ℚ_[q]) - D.a‖ < ε q ∧ ‖(E.b : ℚ_[q]) - D.b‖ < ε q := by
  exact Turn.switch E S ε h

end BSD.Modular.Switch

end OAI.NumberTheory.BirchSwinnertonDyer
