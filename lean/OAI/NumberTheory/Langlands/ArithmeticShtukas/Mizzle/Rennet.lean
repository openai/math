module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Banco.Rinse
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Clip

/-!
# Transporting cuts to the rack
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open _root_.CategoryTheory LatticeModifications Cache DG

section

variable {M : Type} [GeneralizedBooleanAlgebra M] {P : M → Prop}
 {X Y R : DGCat.{0}}

/-- Restriction fully faithful on the bounded objects of interest. -/
def Crisp (p : Enh R X) (B : Enh X Y → Prop) :=
  ∀ a b, B a → B b → Function.Bijective (preMap p (F := a) (G := b))

lemma Tinted.above {p : Enh R X} {B : Enh X Y → Prop}
    (ff : Crisp p B) {r : M → Nick M R Y} (h : Tinted P r)
    {u : M → Nick M X Y}
    (good : ∀ m, P m → (u m).Both B)
    (fit : ∀ m, P m → Nonempty ((u m).pre p ≅ r m)) :
    Tinted P u :=
  clip r h p u fit
    (fun i k hi hk => ff _ _ (good i hi).2 (good k hk).2)
    (fun i hi => (ff _ _ (good i hi).1 (good i hi).2).1)

end


open Supply PIT Emission Cuisine Cache.Stand

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]
variable {M : Type} [GeneralizedBooleanAlgebra M]

namespace Banco

variable {h : Perch x U F G m} {t : Trolley h M}

/-- Bounded scope actually guaranteed in Realizes. -/
def SB (h : Perch x U F G m) (a : Enh h.X (h.tX.Rep h.Y)) :=
  ∀ {z w}, z ∈ F.cone.tube → w ∈ G.cone.tube → ∀ i,
    (h.vX.P.price z).MapBounded (h.vY.P.price w) ((vert _ i).enh.comp a).h

def TB (h : Perch x U F G m) (a : Enh h.X h.X) :=
  ∀ {z w}, z ∈ F.cone.tube → w ∈ F.cone.tube →
    (h.vX.P.price z).MapBounded (h.vX.P.price w) a.h

lemma above {P : M → Prop} (cuts : RawCuts P t)
    (ss : Crisp h.j (SB h)) (tt : Crisp h.j (TB h))
    (real : ∀ Ω, P Ω → (cart t Ω).Realizes (cart t Ω).rack) :
    RackCuts P t where
  S := cuts.S.above ss
    (fun Ω p => ⟨fun z w i => ((real Ω p).boundedS z w i).1,
      fun z w i => ((real Ω p).boundedS z w i).2⟩)
    (fun Ω p => (real Ω p).S)
  T q hot := (cuts.T q hot).above tt
    (fun Ω p => ⟨fun z w => ((real Ω p).boundedT z w q hot).1,
      fun z w => ((real Ω p).boundedT z w q hot).2⟩)
    (fun Ω p => (real Ω p).T q hot)

end Banco
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
