module

public import OAI.NumberTheory.Langlands.AG.GD.GDAcyclic
public import OAI.NumberTheory.Langlands.AG.GD.Cart
import OAI.NumberTheory.Langlands.AG.GD.Cone
import OAI.NumberTheory.Langlands.AG.SpaceZariski
import OAI.NumberTheory.Langlands.AG.SheafBasic

/-! # Acyclicity along cartesian maps -/



noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.GD
open Space

variable {k : Type} [CommRing k] {X Y U V S T : Space k} {G : GD X} {H : GD Y}

namespace Cone

open Langlands

section

variable {c : U ⟶ T} {f : U ⟶ X} {r : X ⟶ Y}
  {M : Map (pair c) G f} {p : S ⟶ T} {y : S ⟶ Y} {F : Map G H r}
  (hF : F.Cart) (z : Cone (M.trans F) p y)
  {u : pb c p ⟶ G.arr} (e : u ≫ F.arr = z.mor)
  (w : u ≫ G.src = pb.fst .. ≫ f)

set_option backward.isDefEq.respectTransparency.types false in
include hF e w in
lemma up_comp {A} (a b : U A) s h i :
    G.comp (M.cross a b h) (u.app ⟨(b,s),i⟩)
        (by rw [(M.cross_edge ..).tgt,← comp_app,w]; rfl) =
    u.app ⟨(a,s), h.trans i⟩ := by
  apply hF.sq.app_ext
  · rw [F.comp]
    have ez (x : pb c p A) :
        F.arr.app (u.app x) = z.leg x.val.1 x.val.2 x.property :=
      congrArg (·.app x) e
    simp only [ez]
    exact z.comp a b s h i
  · rw [src_comp, (M.cross_edge ..).src, ← comp_app,w]; rfl

set_option backward.isDefEq.respectTransparency.types false in
include hF z in
lemma up [Zariski X] (hc : ZarSurj c) : ∃ x, Nonempty (Cone M p x) := by
  obtain ⟨u,e,w⟩ := hF.sq.exists_lift z.mor (pb.fst .. ≫ f)
    (by rw [z.src,Category.assoc])
  obtain ⟨x,hx⟩ := (cover hc p).exists_desc (u ≫ G.tgt) (by
    rintro A ⟨⟨a,s⟩,h⟩ ⟨⟨b,t⟩,i⟩ (eq : s = t)
    subst t
    rw [comp_app,comp_app,← up_comp hF z e w a b s (h.trans i.symm) i,tgt_comp])
  refine ⟨x,⟨{
    leg := fun a s h => u.app ⟨(a,s),h⟩
    edge := ?_
    natural := fun φ _ _ _ => (u.naturality φ _).symm
    comp := up_comp hF z e w }⟩⟩
  intro A a s h
  exact ⟨by rw [← comp_app,w]; rfl, by rw [← comp_app,← hx]; rfl⟩

end
end Cone

variable [BM (Space k)] [Biv (Space k)] [Zariski X] {r : X ⟶ Y}

public lemma Acyclic.of_cart (h : Acyclic H) {F : Map G H r} (hF : F.Cart) :
    Acyclic G where
  obj := inferInstance
  arr :=
    letI := h.obj
    letI := h.arr
    Zariski.of_isPullback hF.sq
  src := h.src.base hF.sq
  lift hc M _ _ p := by
    obtain ⟨V,a,y,ha,⟨z⟩⟩ := h.lift hc (M.trans F) p
    obtain ⟨x,hx⟩ := Cone.up hF z hc
    exact ⟨V,a,x,ha,hx⟩

public lemma Acyclic.action (h : Acyclic H) (P : Action H r) :
    Acyclic P.gd := h.of_cart P.cart

end OAI.NumberTheory.Langlands.AG.GD
