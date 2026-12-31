module

public import OAI.NumberTheory.Langlands.DG.Restrict
public import OAI.NumberTheory.Langlands.DG.AtV

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

universe u v
open CategoryTheory

variable {K L : Shape} {D : DGCat.{u}} {E : DGCat.{v}}

variable {f g h : Diag K D}

theorem Strict.heq_h_map {F G : Strict D E} (e : F = G) {X Y : D.Obj} (x : X ⟶ Y) :
    F.h.map x ≍ G.h.map x := by cases e; rfl

theorem atV_pull (r : L.Hom K) (α : f ⟶ g) (i : L.Obj) :
    atV ((r.pull D).h.map α) i = atV α (r.obj i) :=
  (Strict.comp_h_map ..).symm.trans (eq_of_heq (Strict.heq_h_map (r.vert_pull D i) α))

theorem atV_post (F : Strict D E) (α : f ⟶ g) (i : K.Obj) :
    atV ((F.post K).h.map α) i = F.h.map (atV α i) := by
  have h := Strict.heq_h_map (F.vert_post i) α
  rw [Strict.comp_h_map,Strict.comp_h_map] at h
  exact eq_of_heq h

end OAI.NumberTheory.Langlands.DG
