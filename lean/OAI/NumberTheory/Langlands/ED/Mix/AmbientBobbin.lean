module

public import OAI.NumberTheory.Langlands.ED.Mix.Bobbin.BobbinDecor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor

/-! # Concrete ambient formulas -/

public section

namespace OAI.NumberTheory.Langlands.ED.Mix

open CategoryTheory.Langlands
open ArithmeticIntersections Arith Bobbin
open scoped Ac

variable {R : Arith}

theorem map_swap (A B C : R.Bundle) :
    ((A.tensor B).tensor C).map ((A.tensor C).tensor B) (tSwapRight ..).hom =
      (tSwapRight A.gen B.gen C.gen).hom := by
  erw [tSwapRight_hom, Bundle.map_seq _ ((B.tensor A).tensor C),
    Bundle.map_seq _ (B.tensor (A.tensor C)),
    Bundle.map_tensor, Bundle.map_aid, Bundle.map_tBraid_hom, Bundle.map_tAssoc_hom,
    Bundle.map_tBraid_hom, tSwapRight_hom]
  rfl

variable [R.NeutralTensor]

theorem wire_ambient (X P : R.N) : ((wire R.nInclT).tooth X P).hom = aid _ :=
  (R.ofN (X ⊗ₒ P)).map_aid

theorem gear_ambient (X P : R.N) (C : R.Bundle) :
    ((gear R.nInclT C).tooth X P).hom =
      (tSwapRight (R.ofN X).gen (R.ofN P).gen C.gen).hom := by
  rw [← map_swap]
  change ((R.ofN (X ⊗ₒ P)).tensor C).map _ ((aid _ ⊗ₐ aid _) ≫ₐ _) = _
  erw [tMap_aid, Mor.aid_seq]
  rfl

end OAI.NumberTheory.Langlands.ED.Mix
