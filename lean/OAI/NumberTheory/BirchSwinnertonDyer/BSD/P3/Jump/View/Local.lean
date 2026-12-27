module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.View
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.View.Simultaneous

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.View
open _root_.CategoryTheory CategoryTheory SharedCat

/-- The local jump theorem in rank spaces. -/
theorem thesis (p : Nat.Primes) (C : Type*) [Category* C]
    [Abelian C] [Length C] [Length.Complete C] : Thesis p C := by
  exact thesis_complete

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.View
