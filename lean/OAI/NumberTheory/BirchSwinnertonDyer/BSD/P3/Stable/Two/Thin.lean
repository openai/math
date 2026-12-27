module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two.Image
public import OAI.NumberTheory.BirchSwinnertonDyer.Range

/-!
# Detecting finiteness by two presentations

We use Ind(finite entropy) in Pro-Ind-Pro and the actual category
in the same Pro-Ind-Pro. Their intersection is still finite.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars
open Common P4 Raw Formal
open scoped Formal.Lengths
open Beach

variable (C : Context)

abbrev finCat := Replay.finiteCategory (Book C)
abbrev flimsy := Ind.map (finCat C).ι
abbrev flimsyOut := flimsy C ⋙ Pro.const

variable {C}

abbrev Thin : PIP C → Prop := (flimsyOut C).essImage

lemma thin_ip {X : IP C} (h : (flimsy C).essImage X) :
    Thin (Pro.const.obj X) := by
  obtain ⟨W,⟨i⟩⟩ := h
  exact ⟨W,⟨Pro.const.mapIso i⟩⟩

lemma flimsy_of_fac {X : IP C}
    (h : ∀ (A : Book C) (f : Ind.yoneda.obj A ⟶ X),
      ∃ (T : Curr C) (_ : elen T ≠ ⊤) (i : Ind.yoneda.obj A ⟶ (incl C).obj T)
        (g : (incl C).obj T ⟶ X), i ≫ g = f) :
    (flimsy C).essImage X := by
  refine (Ind.essImage_map_iff (finCat C).ι X).mpr ?_
  intro A f
  obtain ⟨T,s,i,g,e⟩ := h A f
  exact ⟨⟨_,(finLen_const T).mpr s⟩,i,g,e⟩

lemma finite_of_thin {X : PIP C} (a : ActualProbe X) (h : Thin X) : FinLen X := by
  obtain ⟨T,⟨i⟩⟩ := (admits_iff_guest _).mp a
  obtain ⟨W,⟨j⟩⟩ := h
  obtain ⟨⟨B,s⟩,l,r,e⟩ := (Ind.essImage_map_iff (finCat C).ι ((incl C).obj T)).mp
    ⟨W,⟨Pro.const.preimageIso (j ≪≫ i.symm)⟩⟩ (𝟙 (Ind.yoneda.obj (Pro.const.obj T)))
  suffices FinLen (Pro.const.obj T) by
    apply FinLen.iso _ i
    rw [FinLen, guest_length]
    exact (finLen_const T).mp this
  refine FinLen.retract s ⟨Ind.yoneda.preimage l,Ind.yoneda.preimage r,?_⟩
  exact Ind.yoneda.map_injective (by simpa using! e)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two
