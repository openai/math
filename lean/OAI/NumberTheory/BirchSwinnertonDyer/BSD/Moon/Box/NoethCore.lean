module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.BoxCore

/-!
Noetherian boxes. The chain condition is imposed on the **graded**
object (forget differential). `Noeth` applied to cohomology characterizes
bounded constructibility for primary objects in the derived category.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

/-- Ascending chain condition on graded subsheaves. -/
def Noeth {X : Land} (A : Box X) : Prop :=
  WellFounded (fun S T : A.asGraded.Sub => T < S)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
