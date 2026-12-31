module

public import OAI.NumberTheory.Langlands.DG.Fibration
public import OAI.NumberTheory.Langlands.DG.Component

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

namespace Diag

variable {K : Shape} {C D : DGCat} {i : K.Obj} {X : C.Obj} {F : Strict C D}

def LeftTest (f : Diag K C) (u : X ⟶ f.ob i) (g : Diag K C) : Prop :=
  Function.Bijective (fun p : f ⟶ g => u ≫ atV p i)

def RightTest (f : Diag K C) (v : f.ob i ⟶ X) (g : Diag K C) : Prop :=
  Function.Bijective (fun p : g ⟶ f => atV p i ≫ v)

theorem left_post (h : F.QFF) (f : Diag K C) (u : X ⟶ f.ob i) (g : Diag K C) :
    LeftTest ((F.post K).obj f) (i := i) (F.h.map u) ((F.post K).obj g) ↔
      LeftTest f u g := by
  unfold LeftTest
  rw [← ((h.post K).bijective f g).of_comp_iff, ← (h.bijective X (g.ob i)).of_comp_iff']
  apply iff_of_eq
  apply congrArg
  funext p
  dsimp only [Function.comp_apply]
  rw [atV_post,F.h.map_comp]

theorem right_post (h : F.QFF) (f : Diag K C) (v : f.ob i ⟶ X) (g : Diag K C) :
    RightTest ((F.post K).obj f) (i := i) (F.h.map v) ((F.post K).obj g) ↔
      RightTest f v g := by
  unfold RightTest
  rw [← ((h.post K).bijective g f).of_comp_iff, ← (h.bijective (g.ob i) X).of_comp_iff']
  apply iff_of_eq
  apply congrArg
  funext p
  dsimp only [Function.comp_apply]
  rw [atV_post,F.h.map_comp]

theorem lift_image (q : F.QFF) (g : Diag K D) (h : ∀ i, F.h.essImage (g.ob i)) :
    ∃ f : Diag K C, Nonempty ((F.post K).obj f ≅ g) := by
  choose X k using h
  obtain ⟨f,e,_⟩ := q.lift g X (fun i => (k i).some)
  exact ⟨f,⟨e⟩⟩

end Diag
end OAI.NumberTheory.Langlands.DG
