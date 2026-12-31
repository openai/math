module

public import OAI.NumberTheory.Langlands.FiniteArtinImpl
public import OAI.NumberTheory.Langlands.ArtinLine
import OAI.NumberTheory.Langlands.ContinuousMonoidHom.Desc
import OAI.NumberTheory.Langlands.FiniteOrder

public section

namespace OAI.NumberTheory.Langlands

open Langlands

open Langlands.GlobalReciprocity

lemma finiteHeckeLaw [LocalReciprocity] [GlobalReciprocity] [LocalRamificationLaw]
    [ParamFamily.EulerTheory] : FiniteHeckeLaw := by
  intro F _ _ χ hχ
  have ho := χ.isOpen_ker_of_isOfFinOrder hχ
  have hk : (artGlobal F).toMonoidHom.ker ≤ χ.ker := by
    rw [ker_artGlobal]
    exact IsClopen.connectedComponent_subset
      (show IsClopen (χ.ker : Set (IdeleClass F)) from ⟨χ.ker.isClosed_of_isOpen ho,ho⟩) (χ.ker.one_mem)
  obtain ⟨ψ,hψ⟩ := ContinuousMonoidHom.exists_descAlong _ _
    (isOpenQuotientMap_artGlobal F).isQuotientMap hk
  have e : ψ.comp (artGlobal F) = χ := DFunLike.ext _ _ hψ
  have h := artinEuler_ab ψ 1
  rw [e, mul_one] at h
  exact ⟨_,h⟩

end OAI.NumberTheory.Langlands
