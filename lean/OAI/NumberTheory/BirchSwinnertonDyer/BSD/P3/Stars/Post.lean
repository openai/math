module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Regular
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.BaseChange

/-!
Postcompose by an exact functor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars


open CategoryTheory Limits SharedCat

variable {ι G : Type} [Group G] {p : Aster ι G → Prop} {b : Base ι G}
variable {C D : Type*} [Category* C] [Category* D] {X : Subtype p ⥤ C}
variable {ℓ : ℝ} {bw : ι → ℝ}

lemma EpicShrink.post (h : EpicShrink X) (F : C ⥤ D) [F.PreservesEpimorphisms] :
    EpicShrink (X ⋙ F) := by
  intro A B f hf hr
  have := h f hf hr
  change Epi (F.map (X.map f))
  infer_instance

lemma Regular.post [HasZeroMorphisms C] [HasZeroMorphisms D]
    (h : Regular X b) (F : C ⥤ D)
    [F.PreservesEpimorphisms] [F.PreservesZeroMorphisms] [PreservesLimitsOfShape WalkingCospan F] :
    Regular (X ⋙ F) b := by
  obtain ⟨E,H⟩ := h.exists_epic
  exact ⟨h.domain, E.post F, H.post F⟩

variable [Abelian C] [Abelian D] [LinearOrder ι]

private lemma aux {J : Finset ι} {Z : _ ⥤ C} {n : ℤ}
    (h : ((cubeFr J).cochain Z).ExactAt n)
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    ((cubeFr J).cochain (Z ⋙ F)).ExactAt n := by
  refine HomologicalComplex.ExactAt.of_iso ?_ ((cubeFr J).cochainIso F Z)
  rw [HomologicalComplex.exactAt_iff] at *
  exact h.map F

lemma AcyclicShrink.post (h : AcyclicShrink X)
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    AcyclicShrink (X ⋙ F) :=
  fun _ e n hn => aux (h e n hn) F

lemma AcyclicInsert.post (h : AcyclicInsert X ℓ bw)
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    AcyclicInsert (X ⋙ F) ℓ bw :=
  fun _ e he n hn => aux (h e he n hn) F

lemma Stable.post (h : Stable X b ℓ bw)
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    Stable (X ⋙ F) b ℓ bw :=
  ⟨h.stage, h.regular.post F, h.insert.post F⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
