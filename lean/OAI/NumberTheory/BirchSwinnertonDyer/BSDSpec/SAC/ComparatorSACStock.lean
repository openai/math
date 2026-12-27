module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.ComparatorSACSections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACStock

/-! Packaging a stock. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type 1} [SmallCategory C] [Abelian C] [MonoidalCategory C]
  [SharedCat.TensorExact C] [SharedCat.Length C]
  [SharedCat.Length.Multiplicative C] [SharedCat.Length.Complete C]
variable [Linear ℚ C] [SymmetricCategory C]

abbrev stock (W : P2.Wire C) (h : W.Standard) (j : Jets (wire W)) :
    Stock weights where
  C := C
  W := wire W
  sections := sections_mk W h
  jets := j

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
