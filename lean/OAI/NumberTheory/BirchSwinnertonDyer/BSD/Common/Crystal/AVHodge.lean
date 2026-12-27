module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.Semi
import Mathlib.FieldTheory.Finite.GaloisField
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationWeilTate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DPotential
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.IdentityOpen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NeutralImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Semistable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread

/-!
# Local Hodge results for abelian varieties

Apply our split semistable calculation after finite extensions,
using potential semistable reduction. We only need a smooth separated
model with split semiabelian special fiber.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal

open Hodge CategoryTheory IsLocalRing
open scoped BSD.LocalIntAlgebra BSD.ModuleTop BSD.LocalNorm

variable {p : Nat.Primes} (K : Base p) (A : AV K)

private lemma symplectic : Nonempty (Symplectic K (A.VpRep p)) := by
  obtain ⟨b,a,g⟩ := A.exists_symplectic p
  exact ⟨⟨b,a,fun _ _ _ => by rw [chiQp_iota]; exact g ..⟩⟩

private def Success :=
  IsPotST K (A.VpRep p) ∧ Weights K (A.VpRep p) 0 1

-- Use intermediate fields in the standard algebraic closure of K.
section
variable (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L]

private abbrev prolong : AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
  IsAlgClosed.lift

private abbrev normed : NormedAlgebra ℚ_[p] L where
  toAlgebra := inferInstance
  norm_smul_le a x := by
    rw [← IsScalarTower.algebraMap_smul K a x, norm_smul, norm_algebraMap']

attribute [local instance] normed

private abbrev baseL : Base p := K.extend (prolong K L)

private lemma descend (h : Success (baseL K L) (A.bc (algebraMap _ L))) :
    Success K A := by
  have e : K ≤ baseL K L := K.le_extend _
  let i := A.toGS.resVpRep p (prolong K L)
  exact ⟨IsPotST.of_res (h := e) (by rw [K.res_extend]; exact h.1.iso i.symm),
    Weights.of_res (hl := e) (by rw [K.res_extend]; exact h.2.of_iso i.symm)⟩

end

private lemma iso_back {k F E : Type} [Field k] [Field F] [Field E]
    {a : k →+* F} {b : k →+* E}
    {G T : GS k} (v : G.bc a ⟶ T.bc a) (i : F →+* E) (h : i.comp a = b)
    (hv : IsIso (v.bcMap i h)) : IsIso v := by
  subst b
  have : IsIso (v.bc i) := hv
  exact GS.isIso_of_bc v i

private lemma split (T : GS (LocalRes K)) [h : T.IsTorus] :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K L),
      (T.bc (algebraMap _ (LocalRes L))).Split := by
  obtain ⟨n,⟨e⟩⟩ := h.geometric_split (algebraMap _ (AlgebraicClosure (LocalRes K)))
  obtain ⟨F,_,v,hv⟩ := GS.exists_hom_finite_base (X := T)
    (Y := GS.splitTorus (LocalRes K) (Fin n)) e.hom
  have iv : IsIso (GS.NatHom.extendOver v (AlgebraicClosure (LocalRes K))) := by
    rw [hv]; infer_instance
  have : IsIso v := iso_back v _ _ iv
  have sf : (T.bc (algebraMap _ F)).Split := ⟨n,⟨asIso v⟩⟩
  let d : ℕ+ := ⟨Module.finrank (LocalRes K) F,Module.finrank_pos⟩
  let L := LocalFld.ur K d
  have eq : Module.finrank (LocalRes K) F =
      Module.finrank (LocalRes K) (LocalRes L) :=
    (LocalFld.localDeg_ur K d).symm
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (dvd_of_eq eq)
  refine ⟨L,inferInstance,?_⟩
  rw [← f.comp_algebraMap]
  exact sf.bc _

private lemma semiSplit (G : GS (LocalRes K)) [h : G.IsSemiAV] :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K L),
      (G.bc (algebraMap _ (LocalRes L))).IsSplitSemiAV := by
  obtain ⟨T,B,i,f,_,he⟩ := h.exists_extension
  obtain ⟨L,_,s⟩ := split K T
  let a := algebraMap (LocalRes K) (LocalRes L)
  have : (T.bc a).IsSplitTorus := { split := s }
  exact ⟨L, inferInstance, GS.IsSplitSemiAV.of_extension _ _ (B.bc a) (he.bc a)⟩

private lemma semi (M : GroupModel (LocalInt K) A.toGS)
    [M.scheme.IsSmooth] [M.scheme.Separated] [M.scheme.FiniteType]
    [IsIso M.generic] [(M.scheme.bc (residue _)).IsSemiAV] :
    Success K A := by
  obtain ⟨L,_,h⟩ := semiSplit K (M.scheme.bc (residue _))
  let B := A.bc (algebraMap _ L)
  let N : GroupModel (LocalInt L) B.toGS := M.bc (algebraMap _ _) _ rfl
  have : IsIso N.generic := M.bc_generic_isIso _ _ _
  have : N.scheme.IsSmooth := by unfold N GroupModel.bc; dsimp; infer_instance
  have : N.scheme.Separated := by unfold N GroupModel.bc; dsimp; infer_instance
  have : N.scheme.FiniteType := by unfold N GroupModel.bc; dsimp; infer_instance
  have : (N.scheme.bc (residue _)).IsSplitSemiAV := by
    have eq : (residue _).comp (algebraMap (LocalInt K) (LocalInt L)) =
        (algebraMap (LocalRes K) (LocalRes L)).comp (residue _) := rfl
    change (M.scheme.bc ((residue _).comp (algebraMap _ (LocalInt L)))).IsSplitSemiAV
    rw [eq]; exact h
  obtain ⟨c,w⟩ := split_st (baseL K L) (symplectic _ B).some N
  exact descend K A L ⟨c.isPotST,w⟩

private lemma neutral (h : A.special.neutral.IsSemiAV) : Success K A := by
  let M := A.localNeron
  let N : GroupModel (LocalInt K) A.toGS := {
    scheme := M.scheme.identitySub.obj
    generic := M.scheme.identitySub.ι.bc _ ≫ M.generic
  }
  have : IsIso N.generic := by
    have := M.scheme.identitySub_iso _ (GS.nonlocal_fraction _ K)
    unfold N; dsimp; infer_instance
  have : N.scheme.IsSmooth := by unfold N; dsimp; infer_instance
  have : N.scheme.Separated := by unfold N; dsimp; infer_instance
  have : N.scheme.FiniteType := M.scheme.identitySub_ft _ K
  have : (N.scheme.bc (residue _)).IsSemiAV := by
    change (M.scheme.identitySub.obj.bc _).IsSemiAV
    rw [GS.identityObj_bc]
    obtain ⟨e,_⟩ := (Neron.Impl.isNeutral A.special).isoComponent
    exact GS.IsSemiAV.of_iso e.symm
  exact semi K A N

private theorem success : Success K A := by
  let : NontriviallyNormedField (AlgebraicClosure K) := .mk (by
    obtain ⟨x,hx⟩ := NormedField.exists_lt_norm K 1
    exact ⟨algebraMap _ _ x,by rwa [norm_algebraMap']⟩)
  obtain ⟨L,_,_,h⟩ := A.potential_semistable (AlgebraicClosure K)
  exact descend K A L (neutral _ _ h)

theorem av_isPotST : IsPotST K (A.VpRep p) := (success K A).1

theorem av_isDR : IsDR K (A.VpRep p) := by
  obtain ⟨_,_,h⟩ := av_isPotST K A
  exact IsDR.of_res h.isDR

theorem av_weights : Weights K (A.VpRep p) 0 1 := (success K A).2

theorem av_finrank_tangent :
    Module.finrank K (Tangent K (A.VpRep p)) = A.dim := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  exact ((symplectic K A).some.finrank_tangent (av_isDR K A)).trans (A.finrank_Vp p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal
