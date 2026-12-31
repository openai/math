module

public import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Surface
import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Match
import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Artin
import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Transfer
import OAI.NumberTheory.Langlands.Carta.Closure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.CartaStock

/-!
# The unramified-level capsules

Closure for `Surface`.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence

open GlobalLanglandsGroup

private theorem world (F : Type) [Field F] [NumberField F] :
    ∃ W : World F, Sound W ∧ Transfer W.atlas := by
  obtain ⟨K, _, _, _, _, _, _, _, _, _, _, _⟩ := Fun.dreamStock
  obtain ⟨t, h, _, _⟩ := Fun.cartaStock
  let ι := ClosureHom.of (algebraMap ℚ F)
  exact ⟨_, (sound K ι haveDictionary h).1, transfer haveDictionary t⟩

theorem transfers : Transfers := by
  intro F _ _
  obtain ⟨W, s, t⟩ := world F
  exact ⟨W.atlas, s.1, artin W s, t⟩

theorem reciprocity : Reciprocity := by
  intro F _ _
  obtain ⟨W, s, _⟩ := world F
  exact ⟨W, s⟩

end OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence
