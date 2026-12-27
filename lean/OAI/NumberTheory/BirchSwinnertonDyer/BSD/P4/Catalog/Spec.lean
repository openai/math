module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Catalog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ShortWorks

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 Log

variable {R : Realization} [R.World] {M : ModelPlan}

/-- Specification beyond the basic catalog. -/
structure Catalog.Spec (C : Catalog R M ⊤) : Prop where
  shortWorks {α I : Type} [Finite I] [LinearOrder I] (b : Budget α) (B : α → AxBlock ℝ I) :
    (C.station b B).ShortWorks
  bleachHas {α I : Type} [Finite I] [LinearOrder I] (b : Budget α) (B : α → AxBlock ℝ I) :
    (C.station b B).BleachHas
  exactWorks {α I : Type} [Finite I] [LinearOrder I] (b : Budget α) (B : α → AxBlock ℝ I) :
    M.exact → (C.station b B).ExactWorks

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
