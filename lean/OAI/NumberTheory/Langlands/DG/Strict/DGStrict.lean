module

public import OAI.NumberTheory.Langlands.DG.Cat

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

universe u v w t

open CategoryTheory

namespace Strict

variable {C : DGCat.{u}} {D : DGCat.{v}} {E : DGCat.{w}} {P : DGCat.{t}}

theorem ext {F G : Strict C D} (o : ∀ X, F.obj X = G.obj X)
    (m : ∀ {X Y} (f : C.hom X Y), F.map f ≍ G.map f) : F = G := by
  obtain ⟨fo,fm,_⟩ := F
  obtain ⟨go,gm,_⟩ := G
  cases show fo = go from funext o
  cases show @fm = @gm from funext fun _ => funext fun _ => Chain.ext fun f => eq_of_heq (m f)
  rfl

variable (F : Strict C D) (G : Strict D E)

@[simp] theorem comp_obj (X) : (G.comp F).obj X = G.obj (F.obj X) := rfl
@[simp] theorem comp_map {X Y} (f : C.hom X Y) :
    (G.comp F).map f = G.map (F.map f) := rfl
@[simp] theorem id_obj (X : C.Obj) : (id C).obj X = X := rfl
@[simp] theorem id_map {X Y} (f : C.hom X Y) : (id C).map f = f := rfl
@[simp] theorem comp_id : F.comp (id C) = F := rfl
@[simp] theorem id_comp : (id D).comp F = F := rfl
theorem comp_assoc (H : Strict E P) : (H.comp G).comp F = H.comp (G.comp F) := rfl


theorem comp_h_map {X Y} (f : X ⟶ Y) :
    (G.comp F).h.map f = G.h.map (F.h.map f) := by
  obtain ⟨f,rfl⟩ := C.π_surjective f
  rw [h_map_π,h_map_π,h_map_π]
  rfl

theorem comp_h : (G.comp F).h = F.h ⋙ G.h :=
  Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq (comp_h_map F G f))

theorem id_h_map {X Y : C.Obj} (f : X ⟶ Y) : (id C).h.map f = f := by
  obtain ⟨f,rfl⟩ := C.π_surjective f
  rfl

theorem id_h : (id C).h = 𝟭 C.Obj :=
  Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq (id_h_map f))

end Strict
end OAI.NumberTheory.Langlands.DG
