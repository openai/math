module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Entry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Formation

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
open P4

public noncomputable def sectionPotential (B : Basin) (S : Finset Nat.Primes)
    (hs : Guarded S) (Y : Primary) (hy : Entry S Y) : ℂ → ℝ := by
  exact Relative.potential ((OpenPort.analytic B S hs).obj ⟨Y, hy⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
