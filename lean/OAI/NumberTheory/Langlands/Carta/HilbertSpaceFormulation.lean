module

public import OAI.NumberTheory.Langlands.Carta.AutRHStatement
public import OAI.NumberTheory.Langlands.Carta.Dictionary
import OAI.NumberTheory.Langlands.Carta.AutRH.Proof
import OAI.NumberTheory.Langlands.Carta.Closure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.GlobalClosure
import OAI.NumberTheory.Langlands.HilbDual.AlmostL2Closure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Ramanujan
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.RankinSelberg
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.CompletedFunctions
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Tower

/-! AutRH closure. -/

public section

namespace OAI.NumberTheory.Langlands.Carta

open GlobalLanglandsGroup

set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]

attribute [local instance] _root_.OAI.NumberTheory.Langlands.FundamentalCurve.enoughParam

theorem autRH : AutRH (atlas F) := by
  refine AutRH.of_inputs (haveDictionary F) (globalization F).nonempty
    (Closure.ramanujan F)
    (fun _ _ τ ht => by
      obtain ⟨z, hz, D, hd, h⟩ := HilbDual.almostL2_of_tempered τ ht
      exact ⟨z, hz, D, hd, fun x hx y hy p hp μ hμ ↦ h x hx y hy p hp μ⟩)
    (Closure.rankin_product F) ?_
  obtain ⟨_, _, T, _⟩ := Closure.existsTower
  have z := Closure.ze T (.of (algebraMap ℚ F))
  intro n m _ _ P Q
  exact (z.cusp P Q).rh

/-- Ramanujan + automorphic RH capsule. -/
theorem exists_autRH : ∃ A : (∀ n, Atlas F n), AutRH A := by
  exact ⟨_, autRH F⟩

end OAI.NumberTheory.Langlands.Carta
