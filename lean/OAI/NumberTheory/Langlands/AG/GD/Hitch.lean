module

public import OAI.NumberTheory.Langlands.AG.GD.Cart

/-!
# Pulling back the action encoded in a Cart
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.GD.Hitch

open Langlands

open Space
variable {k : Type} [CommRing k]
  {X Y X' Y' : Space k} {G : GD X} {H : GD Y} {G' : GD X'}
  {f : Y ⟶ X} {f' : Y' ⟶ X'} {g : X' ⟶ X}
  (F : Map H G f) (u : Map G' G g) (v : Y' ⟶ Y)
  {A : CommAlgCat k}

structure Lifts (f' : Y' ⟶ X') (a : G'.arr A) (x y : Y' A) : Prop where
  tgt : G'.tgt.app a = f'.app y
  edge : ∃ b, H.Edge b (v.app x) (v.app y) ∧ F.arr.app b = u.arr.app a

variable {F u v} (h : F.Cart) (s : IsPullback v f' f g)

include h s in
lemma Lifts.unique {a : G'.arr A} {x y z}
    (p : Lifts F u v f' a x y) (q : Lifts F u v f' a x z) : y = z := by
  obtain ⟨_,e,t⟩ := p.edge
  obtain ⟨_,e',t'⟩ := q.edge
  cases h.sq.app_ext (t.trans t'.symm) (e.src.trans e'.src.symm)
  exact s.app_ext (e.tgt.symm.trans e'.tgt) (p.tgt.symm.trans q.tgt)

variable (u)
include h s

lemma lifts (a : G'.arr A) (x : Y' A) (e : G'.src.app a = f'.app x) :
    ∃ y, Lifts F u v f' a x y := by
  obtain ⟨b,t,bx⟩ := h.sq.exists_app (u.arr.app a) (v.app x) <| by
    rw [u.src,e,← comp_app,← s.w]; rfl
  obtain ⟨y,by',ty⟩ := s.exists_app (H.tgt.app b) (G'.tgt.app a) <| by
    rw [← F.tgt,t,u.tgt]
  exact ⟨y,ty.symm,b,⟨bx,by'.symm⟩,t⟩

def action : G'.Action f' where
  act a x e := (lifts u h s a x e).choose
  app_act a x e := (lifts u h s a x e).choose_spec.tgt.symm
  act_map φ a x e := by
    apply (lifts u h s (G'.arr.map φ a) (Y'.map φ x) (by simp [e])).choose_spec.unique h s
    obtain ⟨t,b,p,q⟩ := (lifts u h s a x e).choose_spec
    refine ⟨by rw [Hom.naturality,t,Hom.naturality],H.arr.map φ b,?_,?_⟩
    · rw [v.naturality,v.naturality]
      exact p.map φ
    · rw [Hom.naturality,q,Hom.naturality]
  act_id y x e := by
    rw [src_id] at e
    subst y
    exact (lifts u h s (G'.id.app _) x (src_id ..)).choose_spec.unique h s ⟨tgt_id ..,_,H.edge_id _,by
      rw [F.map_id,u.map_id,← comp_app v,s.w]; rfl⟩
  act_comp a b x i e := by
    apply (lifts u h s (G'.comp a b i) x (by simp [e])).choose_spec.unique h s
    obtain ⟨t,_,p,q⟩ := (lifts u h s a x e).choose_spec
    obtain ⟨t',_,p',q'⟩ := (lifts u h s b _ (i.symm.trans t)).choose_spec
    refine ⟨(tgt_comp ..).trans t',_,p.comp p',?_⟩
    rw [F.comp,u.comp]
    exact G.comp_congr q q'

lemma rule (a : G'.arr A) (x : Y' A) (e) :
    Lifts F u v f' a x ((action u h s).act a x e) :=
  (lifts u h s a x e).choose_spec

end OAI.NumberTheory.Langlands.AG.GD.Hitch
