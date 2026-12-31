module

public import OAI.NumberTheory.Langlands.DG.Post
public import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

universe u v
open CategoryTheory

variable {C : DGCat.{0}} {D : DGCat.{u}} {E : DGCat.{v}} {K : Shape}

theorem Strict.post_h_map (G : Strict D E) (F : Enh C D) {X Y : C.Obj} (x : X ⟶ Y) :
    ((G.post C.bar).obj F).h.map x = G.h.map (F.h.map x) := by
  obtain ⟨x,rfl⟩ := C.π_surjective x
  rw [DGCat.Obj.h_map_arm,DGCat.Obj.h_map_arm]
  exact G.post_arm ..

theorem DGCat.Obj.heq_h_map {F G : Enh C D} (e : F = G) {X Y : C.Obj} (x : X ⟶ Y) :
    F.h.map x ≍ G.h.map x := by cases e; rfl

theorem atV_post_enh (F : Enh C D) {f g : Diag K C} (α : f ⟶ g) (i : K.Obj) :
    atV ((F.post K).h.map α) i = F.h.map (atV α i) := by
  have t := DGCat.Obj.heq_h_map (F.vert_post i) α
  rw [Strict.post_h_map,DGCat.Obj.comp_h_map,Strict.enh_h_map] at t
  exact eq_of_heq t

theorem atV_heq {K : Shape} {C : DGCat.{u}} {D : DGCat.{v}} (i : K.Obj)
    {F : Strict C (K ⤇ D)} {G : Strict C D} (h : (vert D i).comp F = G)
    {X Y : C.Obj} (x : X ⟶ Y) :
    atV (F.h.map x) i ≍ G.h.map x := by
  subst G
  exact heq_of_eq (Strict.comp_h_map ..).symm

theorem atV_postFunctor {F G : Enh C D} (α : F ⟶ G) (x : Diag K C) :
    atV ((postFunctor K C D).h.map α) x = (x.pre D).h.map α := by
  have t := atV_heq _ (vert_postFunctor x D) α
  exact eq_of_heq t

@[reassoc] theorem interchange {F G : Enh C D} (α : F ⟶ G)
    {f g : Diag K C} (β : f ⟶ g) :
    (F.post K).h.map β ≫ (g.pre D).h.map α =
      (f.pre D).h.map α ≫ (G.post K).h.map β := by
  have t := atV_nat ((postFunctor K C D).h.map α) β
  rw [atV_postFunctor,atV_postFunctor] at t
  exact t

end OAI.NumberTheory.Langlands.DG
