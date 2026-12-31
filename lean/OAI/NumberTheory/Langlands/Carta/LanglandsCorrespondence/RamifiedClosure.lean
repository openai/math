module

public import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Ramified
import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Characters
import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Relative
import OAI.NumberTheory.Langlands.Carta.Closure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.CartaStock
import OAI.NumberTheory.Langlands.Carta.Stamp.Closure

/-!
# Closure of the full capsule (`Ramified`)
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence

open GlobalLanglandsGroup

theorem simultaneous : Simultaneous := by
  obtain ⟨K, _, _, _, _, _, _, _, _, _, _, _, closed⟩ := Fun.dreamStock
  obtain ⟨_, h, _, _⟩ := Fun.cartaStock
  let ι (F : Type) [Field F] [NumberField F] := ClosureHom.of (algebraMap ℚ F)
  refine ⟨Stamp.foundation, ground K, fun F _ _ => placed K (ι F), ?_⟩
  intro F _ _
  obtain ⟨s, p⟩ := sound K (ι F) haveDictionary h
  obtain ⟨fin, inf⟩ := closed (ι F)
  refine ⟨⟨s, fun v => ⟨finite_geometry _ _ v (fin v), ?_⟩,
      fun v => ⟨infinite_geometry _ _ v (inf v), infinite_comparison _ _ p haveDictionary v⟩⟩,
    embedding _ _, fun E _ _ => relative K (ι F) (ι E)⟩
  intro n hn π ρ m σ hσ
  have : NeZero n := ⟨hn⟩
  obtain ⟨P, i, prof⟩ := p n π ρ m
  obtain ⟨b, hb⟩ := Stamp.ready P v σ (((haveDictionary F n).component P i v σ).mp hσ)
  exact ⟨b, _, hb, weilTrace_of_profile K (ι F) v P ρ prof⟩

end OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence
