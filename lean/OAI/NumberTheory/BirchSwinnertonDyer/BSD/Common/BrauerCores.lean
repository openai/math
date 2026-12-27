module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BrauerInvariant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilCores
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.SES

/-!
# Local invariants under corestriction
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.CategoryTheory CategoryTheory Function

variable {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E]
    [LocalFld F] [LocalFld E] [NormedAlgebra F E] [FiniteDimensional F E]
    (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure E)

namespace Br

private lemma divisible (n : ℕ) (hn : n ≠ 0) (x : AddCircle (1 : ℚ)) :
    ∃ y, n • y = x := by
  induction x using QuotientAddGroup.induction_on with
  | H q =>
    refine ⟨↑(q / n), ?_⟩
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul,mul_div_cancel₀ q (Nat.cast_ne_zero.mpr hn)]

/-- Restriction of Brauer groups between nonarchimedean local fields
is surjective (divisibility of ℚ/ℤ). -/
lemma res_surjective_local : Surjective (res i) := by
  intro x
  obtain ⟨t,ht⟩ := divisible (Module.finrank F E) Module.finrank_pos.ne' (bhn.inv E x)
  obtain ⟨y,rfl⟩ := (bhn.bijective_local F).2 t
  exact ⟨y, (bhn.bijective_local E).1 (by rwa [bhn.res_local])⟩

lemma inv_cores
    (x : ((unitsRep F).res (GalAbs.restrict i)).H 2) :
    bhn.inv F ((unitsRep F).cores (GalAbs.restrict i)
      (GalAbs.restrict_isOpenEmbedding i) 2 x) =
      bhn.inv E ((unitsRep.along i).H 2 x) := by
  obtain ⟨y,hy⟩ := res_surjective_local i ((unitsRep.along i).H 2 x)
  have ha : Function.Injective ((unitsRep.along i).H 2) :=
    (ConcreteCategory.bijective_of_isIso
      ((CRep.HFunctor _ _ 2).map (unitsRep.along i))).1
  obtain rfl : (unitsRep F).restH (GalAbs.restrict i) 2 y = x := ha hy
  rw [CRep.cores_restH, GalAbs.index_range_restrict, map_nsmul, ← hy, bhn.res_local]

end Br

/-- The local invariant commutes with corestriction. -/
theorem muInv_cores (n : ℕ) (x : ((muRep F n).res (GalAbs.restrict i)).H 2) :
    muInv F n ((muRep F n).cores (GalAbs.restrict i)
      (GalAbs.restrict_isOpenEmbedding i) 2 x) =
      muInv E n ((muRep.along n i).H 2 x) := by
  rw [muInv_apply,muInv_apply,muRep.toBr_apply,muRep.toBr_apply,
    ← ConcreteCategory.comp_apply, ← CRep.cores_naturality,
    ConcreteCategory.comp_apply, Br.inv_cores]
  apply congrArg
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply
    ((muRep.along n i).H 2), ← CRep.Hom.H_comp, ← CRep.Hom.H_comp, muRep.along_toUnits]

theorem muInv_cores_inv (n : ℕ) [NeZero n] (x : (muRep E n).H 2) :
    muInv F n ((muRep F n).cores (GalAbs.restrict i)
      (GalAbs.restrict_isOpenEmbedding i) 2
      ((CategoryTheory.inv (muRep.along n i)).H 2 x)) =
      muInv E n x := by
  rw [muInv_cores,← ConcreteCategory.comp_apply, ← CRep.Hom.H_comp,
    IsIso.inv_hom_id, CRep.Hom.H_id]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
