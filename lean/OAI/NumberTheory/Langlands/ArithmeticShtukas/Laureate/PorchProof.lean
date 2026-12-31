module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Porch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Choir
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Turn
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Rise
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Spire

/-!
# Ascend on the porch
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open LatticeModifications

variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]
variable {G : Graph} {J : Type} {m : Seal.Mode} {p : J → Price A.triCat}
  {q : J → Price B.triCat} {r : J → Price C.triCat} {v : G.Rep A.Obj} {k l : ℝ}

open Carousel
variable {d : Enh A B} {F : Enh A C} {H : Enh B C}

lemma Gateau.bake [SealLaw] [TurnLaw] (c : Choir r) [Nonempty J]
    (a : Gateau p r F) :
    ∃ B : DGCat.{0}, ∃ _ : Stable B, ∃ q d, ∃ H : Enh B C,
      Porch p q r d F H ∧ Choir q ∧ Nonempty (F ≅ H.comp d) := by
  obtain ⟨G,g,s,b⟩ := a
  obtain ⟨t,d,u,h,i⟩ := spire ‹Nonempty J› c s b ⟨G,rfl⟩
  exact ⟨t.S, inferInstance,t.price,d,t.test,
    ⟨G,g,t.gen,seal_track c s b ⟨G,rfl⟩,u⟩, h,i⟩

lemma Porch.speed (s : Porch p q r d F H) : Speed q r 1 H :=
  let ⟨_,_,_,_,u⟩ := s
  Speed.one.mpr u.pin.spec.display

lemma Porch.face (s : Porch p q r d F H) : Speed p q 1 d :=
  let ⟨_,_,_,_,u⟩ := s
  Speed.one.mpr u.display

lemma Porch.stair [BUP.Law] (s : Porch p q r d F H) (c : Choir q) : Stair p q d :=
  let ⟨_,_,_,_,u⟩ := s
  Laureate.stair u c

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
