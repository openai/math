module

public import OAI.NumberTheory.Langlands.ED.Physical.Voyager
public import OAI.NumberTheory.Langlands.ED.Physical.Dance

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable [Division] {R : Arith} {s : Scalar R}
variable [Division.Laws] [PencilExtension.{0}]

variable [R.Coherent] [AnomalyAPI]

theorem Spark.embark (v : s.Valid) {t : Tests R} (p : ∀ q, Spark s q (t q)) :
    Voyager s (fun q => shift (t q)) := by
  have a := physical v p
  refine ⟨a.test, a.cycles, fun q => ?_⟩
  rw [← (p q).entry]
  exact openCap v (p q).vertical ..

end OAI.NumberTheory.Langlands.ED.Physical
