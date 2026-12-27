module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CoreDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MulDescent

/-!
# Extending scalar systems
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open CategoryTheory Log

variable {A P S R : Type*} [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [Ring R] {r : P}
variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
variable {G H : Layout A P S r} {L : Plot R} {M : Support A R}

namespace Scalar

/-- A scalar with a plan satisfying the box criterion extends.
The equivalence with the old scalar realizes the plan, i.e.
new sections have the prescribed images in old sections. -/
theorem extend (W : Scalar G L M) {h : G ≤ H} (a : G.HasBounds)
    (T : W.Plan h) (p : W.Boxes T) :
    ∃ X : Scalar H L M, ∃ g : (X.restrict h).Eqv W,
      T.Realizes (V := X.toScalarCore) g.toEqv := by
  obtain ⟨X,g,r⟩ := T.exists_extension a
  let J : MulJob W h X := ⟨a,T,p,g,r⟩
  exact ⟨J.scalar,J.eqv,J.realizes⟩

end Scalar
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
