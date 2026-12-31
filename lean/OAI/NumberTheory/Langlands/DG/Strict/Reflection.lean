module

public import OAI.NumberTheory.Langlands.DG.DGReflect

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Strict

open CategoryTheory

variable {C : DGCat} {D : DGCat} {F : Strict C D} {X : D.Obj} {Y Z : C.Obj}

theorem Reflects.ext {u : X ⟶ F.obj Y} (r : F.Reflects u) {f g : Y ⟶ Z}
    (e : u ≫ F.h.map f = u ≫ F.h.map g) : f = g := (r Z).1 e

theorem Reflects.desc {u : X ⟶ F.obj Y} (r : F.Reflects u) (v : X ⟶ F.obj Z) :
    ∃ f, u ≫ F.h.map f = v := (r Z).2 v

theorem Coreflects.ext {u : F.obj Y ⟶ X} (r : F.Coreflects u) {f g : Z ⟶ Y}
    (e : F.h.map f ≫ u = F.h.map g ≫ u) : f = g := (r Z).1 e

theorem Coreflects.lift {u : F.obj Y ⟶ X} (r : F.Coreflects u) (v : F.obj Z ⟶ X) :
    ∃ f, F.h.map f ≫ u = v := (r Z).2 v

theorem Reflects.iso {u : X ⟶ F.obj Y} (r : F.Reflects u) {v : X ⟶ F.obj Z}
    (t : F.Reflects v) : ∃ e : Y ≅ Z, u ≫ F.h.map e.hom = v := by
  obtain ⟨f,a⟩ := r.desc v
  obtain ⟨g,b⟩ := t.desc u
  exact ⟨⟨f,g,r.ext (by rw [Functor.map_comp,← Category.assoc,a,b,F.h.map_id]; exact (Category.comp_id _).symm),
    t.ext (by rw [Functor.map_comp,← Category.assoc,b,a,F.h.map_id]; exact (Category.comp_id _).symm)⟩,a⟩

theorem Coreflects.iso {u : F.obj Y ⟶ X} (r : F.Coreflects u) {v : F.obj Z ⟶ X}
    (t : F.Coreflects v) : ∃ e : Y ≅ Z, F.h.map e.hom ≫ v = u := by
  obtain ⟨f,a⟩ := t.lift u
  obtain ⟨g,b⟩ := r.lift v
  exact ⟨⟨f,g,r.ext (by rw [Functor.map_comp,Category.assoc,b,a,F.h.map_id,Category.id_comp]),
    t.ext (by rw [Functor.map_comp,Category.assoc,a,b,F.h.map_id,Category.id_comp])⟩,a⟩


theorem Reflects.transport {u : X ⟶ F.obj Y} (r : F.Reflects u) (e : Y ≅ Z) :
    F.Reflects (u ≫ F.h.map e.hom) := by
  intro W
  simp only [Category.assoc,← Functor.map_comp]
  exact (r W).comp e.symm.homFromEquiv.bijective

theorem Coreflects.transport {u : F.obj Y ⟶ X} (r : F.Coreflects u) (e : Z ≅ Y) :
    F.Coreflects (F.h.map e.hom ≫ u) := by
  intro W
  simp only [← Category.assoc,← Functor.map_comp]
  exact (r W).comp e.homToEquiv.bijective

def HasReflection (F : Strict C D) (X : D.Obj) : Prop := ∃ Y, ∃ u : X ⟶ F.obj Y, F.Reflects u
def HasCoreflection (F : Strict C D) (X : D.Obj) : Prop := ∃ Y, ∃ u : F.obj Y ⟶ X, F.Coreflects u

variable {K : Shape} [Stable C] {x : Diag K D}

theorem reflection_diag (h : ∀ i, F.HasReflection (x.ob i)) :
    ∃ (y : Diag K C) (η : x ⟶ (F.post K).obj y),
      ∀ i, F.Reflects (Y := y.ob i) (atV η i) := by
  choose Y u hu using h
  obtain ⟨y,η,rfl,e⟩ := F.exists_reflect x Y u hu
  refine ⟨y,η,?_⟩
  intro i
  have w : atV η i = u i := eq_of_heq (e i)
  exact (congrArg (fun f => F.Reflects (Y := y.ob i) f) w).mpr (hu i)

theorem coreflection_diag (h : ∀ i, F.HasCoreflection (x.ob i)) :
    ∃ (y : Diag K C) (η : (F.post K).obj y ⟶ x),
      ∀ i, F.Coreflects (Y := y.ob i) (atV η i) := by
  choose Y u hu using h
  obtain ⟨y,η,rfl,e⟩ := F.exists_coreflect x Y u hu
  refine ⟨y,η,?_⟩
  intro i
  have w : atV η i = u i := eq_of_heq (e i)
  exact (congrArg (fun f => F.Coreflects (Y := y.ob i) f) w).mpr (hu i)

theorem hasReflection_diag (h : ∀ i, F.HasReflection (x.ob i)) :
    (F.post K).HasReflection x := by
  obtain ⟨y,η,r⟩ := reflection_diag h
  exact ⟨_,_,F.reflects η r⟩

theorem hasCoreflection_diag (h : ∀ i, F.HasCoreflection (x.ob i)) :
    (F.post K).HasCoreflection x := by
  obtain ⟨y,η,r⟩ := coreflection_diag h
  exact ⟨_,_,F.coreflects η r⟩

theorem Reflects.vertex {y : Diag K C} {η : x ⟶ (F.post K).obj y}
    (r : (F.post K).Reflects η) (h : ∀ i, F.HasReflection (x.ob i)) (i) :
    F.Reflects (Y := y.ob i) (atV η i) := by
  obtain ⟨z,μ,t⟩ := reflection_diag h
  obtain ⟨e,rfl⟩ := (F.reflects μ t).iso r
  rw [atV_comp,atV_post]
  exact (t i).transport (isoV e i)

theorem Coreflects.vertex {y : Diag K C} {η : (F.post K).obj y ⟶ x}
    (r : (F.post K).Coreflects η) (h : ∀ i, F.HasCoreflection (x.ob i)) (i) :
    F.Coreflects (Y := y.ob i) (atV η i) := by
  obtain ⟨z,μ,t⟩ := coreflection_diag h
  obtain ⟨e,rfl⟩ := r.iso (F.coreflects μ t)
  rw [atV_comp,atV_post]
  exact (t i).transport (isoV e i)

end Strict
end OAI.NumberTheory.Langlands.DG
