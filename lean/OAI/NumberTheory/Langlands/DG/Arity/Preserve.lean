module

public import OAI.NumberTheory.Langlands.DG.Strict.Reflection
public import OAI.NumberTheory.Langlands.DG.Arity.Basic
public import OAI.NumberTheory.Langlands.DG.Linear

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Arity

open CategoryTheory Limits




def SumPres {C : Type*} {D : Type*} [Category C] [Category D] (F : C ⥤ D) : Prop :=
  ∀ {I : Type} {x : I → C} {y} {j : ∀ i, x i ⟶ y}, Sums j → Sums (fun i => F.map (j i))

def ProdPres {C : Type*} {D : Type*} [Category C] [Category D] (F : C ⥤ D) : Prop :=
  ∀ {I : Type} {x : I → C} {y} {p : ∀ i, y ⟶ x i}, Prods p → Prods (fun i => F.map (p i))

variable {C : DGCat} {D : DGCat} {F : Strict C D}

theorem FinSupp.reflect {X : D.Obj} {Y : C.Obj} (k : FinSupp X)
    {u : X ⟶ F.h.obj Y} (r : F.Reflects u) (s : SumPres F.h) : FinSupp Y := by
  intro I x y j h P zero add edge f
  obtain ⟨g,a,b⟩ := k (s h) (fun w => ∃ g : Y ⟶ y, P g ∧ u ≫ F.h.map g = w)
    ⟨_,zero,by simp⟩
    (by rintro _ _ ⟨g,hg,rfl⟩ ⟨l,hl,rfl⟩; exact ⟨_,add g l hg hl, by simp⟩)
    (by intro i a; obtain ⟨g,rfl⟩ := r.desc a; exact ⟨_,edge i g,by simp⟩)
    (u ≫ F.h.map f)
  exact r.ext b ▸ a

end Arity
end OAI.NumberTheory.Langlands.DG
