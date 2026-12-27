module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Formation
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Section
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
open P4

public theorem sectionPotential_eq_def (B : Basin) (S : Finset Nat.Primes)
    (hs : Guarded S) (Y : Primary) (hy : Entry S Y) :
    sectionPotential B S hs Y hy =
      Relative.potential ((OpenPort.analytic B S hs).obj ⟨Y, hy⟩) := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
