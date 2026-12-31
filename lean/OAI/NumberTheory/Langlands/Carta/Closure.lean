module

public import OAI.NumberTheory.Langlands.Carta.Dictionary
import OAI.NumberTheory.Langlands.Carta.Theorem
import OAI.NumberTheory.Langlands.RegularClosure
import OAI.NumberTheory.Langlands.ReductionClosure
import OAI.LieTheory.Langlands.HaarClosure
import OAI.RepresentationTheory.Langlands.FlathClosure
import OAI.NumberTheory.Langlands.Satake.LawClosure
import OAI.RepresentationTheory.Langlands.CoreClosure
import OAI.NumberTheory.Langlands.ArchGL.Correspondence
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Ramanujan

/-! Carta closure -/

public section

namespace OAI.NumberTheory.Langlands.Carta

open LieTheory.Langlands GlobalLanglandsGroup RepresentationTheory.Langlands

set_option autoImplicit false

/-- Two further background instances in support of reading Carta statements. -/
theorem prelim {F : Type} [Field F] [NumberField F] (v : Place F) (n : ℕ) :
    CompleteSpace v.Comp ∧ BorelSpace (MGL n v.Comp) :=
  ⟨inferInstance, inferInstance⟩

attribute [local instance]
  hasFiniteVolume haveUnipotentDHaar hasFlath Satake.law hasArchInd
  ArchGL.haveCorrespondence

theorem haveDictionary : HaveDictionary := by
  intro F _ _ n _
  refine dictionary F n (spectralConvention n F) ?_ (Closure.satake F n) ?_
  · intro w ι _ _ s
    infer_instance
  · intro P v
    exact (HilbDual.tempered_arch _).mp (Closure.ramanujan F n le_top P v)

theorem charter (F : Type) [Field F] [NumberField F] (n : ℕ) [NeZero n] :
    ∃ A : Atlas F n, A.Charter := by
  exact ⟨_, (haveDictionary F n).charter⟩

end OAI.NumberTheory.Langlands.Carta
