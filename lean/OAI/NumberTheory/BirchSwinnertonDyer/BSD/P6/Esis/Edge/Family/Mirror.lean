module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.BettiHinge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.MirrorProof

/-!
# Mirror lemma for the family
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge

open CategoryTheory BSD.Common BSD.Plate
open scoped BSD.Common.Analytic Real
open Sing

namespace Family

variable {D t : ℕ} [NeZero D]
variable {X : QP ℚ} {B : Scene (X.pt here)} {b : Book D t B}
variable (fam : Family X b)

/-- Removing mirrors preserves signed cohomology. -/
theorem hinge : BettiHinge fam.enter Swirl.sign fam.spin fam.twirl := by
  exact mirrorHinge fam

/-- Restriction to the mirror complement detects signed cohomology. -/
theorem detect (x : Betti (X.pt here) ℚ)
    (hx : ∀ g : Swirl D t, qPull (fam.spin g) x = Swirl.sign g • x)
    (hy : qPull fam.enter x = 0) : x = 0 :=
  fam.hinge.detect x ((tilt_congr _ hx).trans (tilt_signed _ x)) hy

end Family

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge
