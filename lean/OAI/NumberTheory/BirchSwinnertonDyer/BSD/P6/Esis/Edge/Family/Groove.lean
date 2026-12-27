module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Family.Stave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Family.GrooveProof

/-!
# Grooves via torsion incidences
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge

open CategoryTheory BSD.Common BSD.Plate
open scoped BSD.Common.Analytic Real

namespace Family

variable {D t : ℕ} [NeZero D]
variable {X : QP ℚ} {b : Book D t (X.scene here)}
variable (fam : Family X b)

/-- Present the edge units via divisors. -/
theorem groove (ht : 0 < t) (h : fam.Grooved) (a : Token D t) :
    Nonempty (fam.Groove a) := by
  exact grooveTheorem fam ht h a

end Family

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge
