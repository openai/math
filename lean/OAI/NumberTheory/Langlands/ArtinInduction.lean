module

public import OAI.NumberTheory.Langlands.ArtinAPI
public import OAI.NumberTheory.Langlands.Place.ArtinMackey
public import OAI.NumberTheory.Langlands.ParamFamily.InductionAPI
public import OAI.NumberTheory.Langlands.IndFiniteAPI
import OAI.NumberTheory.Langlands.ArtinFamily
import OAI.NumberTheory.Langlands.ParamInd
import OAI.NumberTheory.Langlands.ArchMap
import OAI.NumberTheory.Langlands.ClosureHom.Open
import OAI.NumberTheory.Langlands.FinPlace.Residue

@[expose] public section

open NumberField

namespace OAI.NumberTheory.Langlands

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

/-- Parameter compatibility with pullback of the Hecke character. -/
def ArtinPull (χ : HeckeChar F) (f : F →+* E) (η : HeckeChar E) : Prop :=
  ∀ (v : Place F) (w : Place E) (h : w.restrict f = v),
    (χ.localComponent v).toParam.comp (Place.mapWeil f h) = (η.localComponent w).toParam

lemma ClosureHom.goodInd_galMap (f : ClosureHom F E) : Param.GoodInd f.galMap := by
  have h : f.base.Finite := by
    let := f.base.toAlgebra
    exact (inferInstance : Module.Finite F E)
  exact ⟨⟨(f.galMap.continuous.isClosedEmbedding (f.injective_galMap h)).isEmbedding,
    f.isOpen_range h⟩, Subgroup.finiteIndex_iff_finite_quotient.mpr
    (Subgroup.quotient_finite_of_isOpen _ (f.isOpen_range h))⟩

namespace ArtinPull

variable (f : ClosureHom F E) {χ : HeckeChar F} {η : HeckeChar E}
    (h : ArtinPull χ f.base η) (P : Param (AbsGal E))
include h

lemma dual_ind {v : Place F} {ι : Type} [Fintype ι] {w : ι → Place E}
    (hw : Place.IsFiber v f.base w) :
    (artinLocal (P.ind f.galMap) χ v).dual =
      ∑ i, (artinLocal P η (w i)).dual.ind (Place.mapWeil f.base (hw.restrict i)) := by
  let b i := Place.mapWeil f.base (hw.restrict i)
  have hb i : Param.GoodInd (b i) := Param.goodInd_localWeil_map ..
  obtain ⟨r,hr⟩ := hw.mackey_galWeil f
  have he := P.ind_mackey (fun i ↦ (w i).galWeil) b f.goodInd_galMap hb hr
  simp only [artinLocal, Param.dual_mul, Param.dual_dual]
  unfold Place.galWeil at he
  rw [he, Param.dual_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Param.dual_ind, Param.ind_mul]; simp [b, h _ _]

variable [LocalWeil.IndFiniteAPI]

lemma family :
    (artinFamily (P.ind f.galMap) χ).IsInduction f.base (artinFamily P η) where
  finite v := by
    have hw := Place.isFiber_finite v f.base
    refine ⟨fun w ↦ Place.mapWeil f.base (hw.restrict w),
      fun w ↦ LocalWeil.indFinite_map .., ?_⟩
    rw [artinFamily_finite, dual_ind f h P hw, Param.comp_sum]
    exact Finset.sum_congr rfl fun w _ ↦ Param.comp_ind_fst _ (Param.goodInd_localWeil_map ..)
  infinite v := by
    classical
    have hw := Place.isFiber_infinite v f.base
    exact ⟨fun w ↦ Place.mapBar _ (hw.restrict w),
      fun _ ↦ (Place.mapBar_isometry _ _).continuous, dual_ind f h P hw⟩

lemma euler [ParamFamily.InductionTheory] :
    (artinEuler (P.ind f.galMap) χ).IsInduction f.base (artinEuler P η) :=
  ParamFamily.isInduction_euler (family f h P)
    (artinFamily_compatibleDim ..) (artinFamily_compatibleDim ..)
    (artinFamily_almostUnramified ..) (artinFamily_almostUnramified ..)
    FinPlace.resCard_comp FinPlace.resCard_comp

end ArtinPull

lemma artinPull_one (f : F →+* E) : ArtinPull 1 f 1 := by
  intro v w _
  simp

end OAI.NumberTheory.Langlands
