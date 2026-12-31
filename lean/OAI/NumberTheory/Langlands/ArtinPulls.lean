module

public import OAI.NumberTheory.Langlands.ArtinImpl
import OAI.NumberTheory.Langlands.LocalCharMap
import OAI.NumberTheory.Langlands.TraceNormProperties

/-! # Pulling the Hecke twist in Brauer induction -/

public section

namespace OAI.NumberTheory.Langlands

theorem hasPulls [LocalReciprocity] : HasPulls := by
  intro F E _ _ _ _ f χ hχ
  refine ⟨χ.comp (IdeleClass.norm f), ?_, fun x ↦ hχ _⟩
  intro v w h
  apply LocalChar.comp_toParam
  intro x
  change χ (IdeleClass.norm f (IdeleClass.single w x)) = _
  rw [IdeleClass.norm_single f h]
  rfl

end OAI.NumberTheory.Langlands
