module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.Parameters
public import OAI.NumberTheory.BirchSwinnertonDyer.ArtinCoind
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.CoindCharacter

/-!
# Coinduction from a totally complex field
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep

open NumberField _root_.Representation Representation

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

private lemma no_fixed_embedding (j : F →ₐ[ℚ] AlgebraicClosure ℚ) :
    ¬ ∀ x, qbarConj (j x) = j x := by
  intro h
  apply IsTotallyComplex.complexEmbedding_not_isReal
    (qbarComplex.toRingHom.comp j.toRingHom)
  rw [ComplexEmbedding.isReal_iff]
  ext x
  exact ((qbarComplex_qbarConj (j x)).symm.trans (congrArg qbarComplex (h x)))

lemma dPlus_eq_dMinus_coind (A : ArtinRep F) :
    (A.coind ℚ).dPlus = (A.coind ℚ).dMinus := by
  apply Nat.cast_injective (R := ℂ)
  rw [← sub_eq_zero, ← character_qbarConj]
  let i := GalAbs.lift ℚ F
  have := restrict_finiteIndex i
  let := Fintype.ofFinite (GalAbs ℚ ⧸ (GalAbs.restrict i).toMonoidHom.range)
  rw [character_coind_with A i, induceCharacter_apply]
  refine Finset.sum_eq_zero (fun x _ => extendHere_of_notMem _ _ ?_)
  intro hx
  have h := (GalAbs.mem_range_restrict i _).mp hx
  apply no_fixed_embedding (x.out.toAlgHom.comp (GalAbs.embedding i))
  intro y
  change qbarConj (x.out (GalAbs.embedding i y)) = x.out (GalAbs.embedding i y)
  simpa using congrArg x.out (h y)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep
