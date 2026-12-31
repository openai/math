module

public import OAI.NumberTheory.Langlands.SelmerGlobal
public import OAI.NumberTheory.Langlands.FRep.Functor
public import OAI.NumberTheory.Langlands.FinPlace.Above
import OAI.NumberTheory.Langlands.GlobalMap
import OAI.NumberTheory.Langlands.FRep.SelmerConjMap
import OAI.NumberTheory.Langlands.FRep.ConditionRestrict
import OAI.NumberTheory.Langlands.ClosureHom.OpenEmbedding
import OAI.NumberTheory.Langlands.ClosureHom.ConjMap
import OAI.Analysis.Langlands.NormedFieldIsometries
import OAI.NumberTheory.Langlands.DegreeMap
import OAI.NumberTheory.Langlands.Place.Map

/-!
# Detection of local and global Bloch–Kato conditions under restriction
-/

@[expose] public section
noncomputable section

/-!
## Restriction of classes along a square
-/

namespace OAI.NumberTheory.Langlands.FRep

variable {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E]

lemma H1Functorial.square
    {K L M N : Type} [Field K] [Field L] [Field M] [Field N]
    {m : (Y : FRep E (AbsGal N)) → Submodule E Y.H1} (hm : H1Functorial m)
    {i : ClosureHom K L} {j : ClosureHom L N}
    {i' : ClosureHom K M} {j' : ClosureHom M N}
    (h : j.base.comp i.base = j'.base.comp i'.base)
    (X : FRep E (AbsGal K)) (z : X.H1) :
    (X.galRes i).galResH1 j (X.galResH1 i z) ∈ m _ ↔
      (X.galRes i').galResH1 j' (X.galResH1 i' z) ∈ m _ := by
  obtain ⟨s, hs⟩ := ClosureHom.exists_conj_square h
  let a := i.galMap.toMonoidHom.comp j.galMap.toMonoidHom
  let b := i'.galMap.toMonoidHom.comp j'.galMap.toMonoidHom
  unfold galResH1 galRes
  rw [resH1_comp, resH1_comp]
  have ha : Continuous a := i.galMap.continuous.comp j.galMap.continuous
  have hb : Continuous b := i'.galMap.continuous.comp j'.galMap.continuous
  change X.resH1 a ha z ∈ m _ ↔ X.resH1 b hb z ∈ m _
  rw [← hm.congr_mem_iff (X.conjMapEquiv a b s hs),
    resH1_conjugate _ _ _ _ hb]

end OAI.NumberTheory.Langlands.FRep

/-!
## Detection of local Bloch–Kato conditions under restriction
-/

namespace OAI.NumberTheory.Langlands.FRep

open Analysis.Langlands ArithmeticGeometry.Langlands

variable [PeriodRings]
    {K L : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    (p : ℕ) [Fact p.Prime]
    {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra ℚ_[p] E]
    (X : FRep E (AbsGal K))

private lemma change_period (Y : FRep E (AbsGal L))
    (i : ClosureHom K L) (hi : Isometry i.base)
    (hK : (resChar K).val = p) (hL : (resChar L).val = p) (b) :
    Y.pCondition (pGal L p hL) b =
      Y.pCondition ((pGal K p hK).comp i.galMap.toMonoidHom) b := by
  have he : (pClosure L p hL).base = (i.comp (pClosure K p hK)).base :=
    ringHom_eq_of_rat_dense (Padic.denseRange_ratCast p) _ _ (isometry_pClosure L p hL).continuous
      (hi.continuous.comp (isometry_pClosure K p hK).continuous)
  obtain ⟨s, hs⟩ := ClosureHom.exists_conj he
  simp_rw [ClosureHom.comp_galMap_apply] at hs
  exact Y.pCondition_conj s hs b

lemma galResH1_mem_localCondition
    (i : ClosureHom K L) (hi : Isometry i.base) (b) (z) :
    X.galResH1 i z ∈ (X.galRes i).localCondition p b ↔ z ∈ X.localCondition p b := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[p] E).injective
  have hf : i.base.Finite :=
    letI := normedAlgebraOfIsometry _ hi
    LocalFld.finiteDimensional K L
  have : i.galMap.toMonoidHom.range.FiniteIndex :=
    i.finiteIndex_range hf
  have he : resChar K = resChar L := by
    rw [resChar_eq_iff, ← hi.norm_map_of_map_zero (map_zero i.base), map_natCast, ← resChar_eq_iff]
  by_cases hK : (resChar K).val = p
  · have hL : (resChar L).val = p := he ▸ hK
    rw [localCondition_at _ hL, localCondition_at _ hK, change_period p _ i hi hK hL]
    exact X.resH1_mem_pCondition_iff i.galMap.toMonoidHom i.galMap.continuous z _ b
  · have hL : (resChar L).val ≠ p := he ▸ hK
    have hI : (AbsGal.inertia K).comap i.galMap.toMonoidHom = AbsGal.inertia L :=
      Subgroup.ext (i.galMap_mem_inertia hi.continuous)
    rw [localCondition_away _ hL, localCondition_away _ hK, ← hI]
    exact X.resH1_mem_awayCondition_iff i.galMap.toMonoidHom i.galMap.continuous z _ b

end OAI.NumberTheory.Langlands.FRep

/-!
## Detection of global Bloch–Kato conditions under restriction
-/

namespace OAI.NumberTheory.Langlands.FRep

variable [PeriodRings]
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime]
    {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra ℚ_[p] E]
    (X : FRep E (AbsGal F)) (T : Finset (FinPlace F)) (i : ClosureHom F K)

open FinPlace

lemma loc_galResH1_mem {v : FinPlace F} {w : FinPlace K} (h : w.restrict i.base = v)
    (b) (z) :
    (X.galRes i).locH1 w (X.galResH1 i z) ∈ ((X.galRes i).loc w).localCondition p b ↔
      X.locH1 v z ∈ (X.loc v).localCondition p b := by
  have hv : w.toPlace.restrict i.base = v.toPlace := congrArg FinPlace.toPlace h
  let j := ClosureHom.of (Place.map i.base hv)
  have he : w.loc.base.comp i.base = j.base.comp v.loc.base :=
    DFunLike.ext _ _ (fun x => (Place.map_algebraMap _ hv x).symm)
  have hj : Isometry j.base := Place.isometry_map _ hv
  exact ((localCondition_functorial p b).square he X z).trans
    ((X.loc v).galResH1_mem_localCondition p j hj b (X.locH1 v z))

lemma galResH1_mem_selmerBy (b : FinPlace F → BK) (z) :
    X.galResH1 i z ∈ (X.galRes i).selmerBy p (fun w => b (w.restrict i.base)) ↔
      z ∈ X.selmerBy p b := by
  simp_rw [mem_selmerBy, loc_galResH1_mem p X i rfl]
  symm
  exact (restrict_surjective i.base).forall

lemma galResH1_mem_selmerOver (z) :
    X.galResH1 i z ∈ (X.galRes i).selmerOver p (above i.base T) ↔
      z ∈ X.selmerOver p T := by
  unfold selmerOver
  have e : BK.gOn (above i.base T) = fun w => BK.gOn T (w.restrict i.base) := by
    funext w
    classical
    unfold BK.gOn
    exact if_congr (mem_above _) rfl rfl
  rw [e, galResH1_mem_selmerBy]

end OAI.NumberTheory.Langlands.FRep
