module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Banco.Rinse
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Basin
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Banco.Afterglow

/-!
# Pouring out cisterns from a rack
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open _root_.CategoryTheory LatticeModifications Cache DG

open Supply PIT Emission Cuisine Cache.Stand

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]
variable {M : Type} [GeneralizedBooleanAlgebra M]

namespace Banco

variable {h : Perch x U F G m} {t : Trolley h M}

variable {P : M → Prop}

lemma RackCuts.potT (cuts : RackCuts P t)
    {g : M → Set (Nick M h.X h.X)}
    (q) (hot : t.HotY q) (mem : ∀ Ω, P Ω → (cart t Ω).rack.T q ∈ g Ω) :
    Cistern P g :=
  ⟨_,mem,(cuts.T q hot).spotlit.cuts⟩

lemma RackCuts.potS (cuts : RackCuts P t)
    {g : M → Set (Nick M h.X h.Y)}
    (p) (mem : ∀ Ω, P Ω → (cart t Ω).rack.SAt p ∈ g Ω) :
    Cistern P g :=
  ⟨_,mem,(cuts.SAt p).cuts⟩

end Banco
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
