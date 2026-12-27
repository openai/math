module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Maps

/-!
# Exactness for strict band morphisms

A morphism fitting toll one gives natural transformations on diagrams.
`tailLimit` packages the exact functor on diagrams.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat

namespace BSD.P4.Wide.Band

universe v
variable {C : Type*} [Category.{v} C] [Abelian C]
variable (X : Band C)

variable {X} {Y Z : Band C}

def tailLimit : (ℝᵒᵖ ⥤ C) ⥤ IP C :=
  (Functor.whiskeringRight _ _ _).obj Pro.const ⋙ lim ⋙ Ind.yoneda

instance : PreservesFiniteLimits (tailLimit (C := C)) := by
  unfold tailLimit
  exact ⟨fun _ _ _ => inferInstance⟩

instance : PreservesFiniteColimits (tailLimit (C := C)) := by
  unfold tailLimit
  exact ⟨fun _ _ _ => inferInstance⟩

instance : (tailLimit (C := C)).Additive :=
  Functor.additive_of_preserves_binary_products _

set_option backward.isDefEq.respectTransparency false

/-- The `tailLimit` action is characterized by finite band squares. -/
lemma eq_tailLimit_map {k k' : ℝ} (u : X.tail k ⟶ Y.tail k')
    (f : X.tailDiagram k ⟶ Y.tailDiagram k')
    (h : ∀ l, u ≫ Y.tailπ k' l = X.tailπ k l ≫ IP.const.map (f.app (.op l))) :
    u = tailLimit.map f := by
  apply Y.tail_ext
  intro l
  rw [h]
  have := congrArg Ind.yoneda.map
    (limMap_π (Functor.whiskerRight f Pro.const) (.op l)).symm
  rw [Functor.map_comp, Functor.map_comp] at this
  exact this

namespace Hom

variable {m : X ⟶ Y} (p : m.Fits 1)

def tailDiagramMap (p : m.Fits 1) (k : ℝ) :
    X.tailDiagram k ⟶ Y.tailDiagram k where
  app l := m.app (p.refl k) (p.refl l.unop)
  naturality _ _ f :=
    (m.tr_app le_rfl (leOfHom f.unop) _ _).trans (m.app_tr ..).symm

lemma tailMap_eq (k : ℝ) :
    m.tailMap (p.refl k) = tailLimit.map (tailDiagramMap p k) :=
  eq_tailLimit_map _ _ (fun l => m.tailMap_π (p.refl k) (p.refl l))

def headDiagramMap (p : m.Fits 1) (l : ℝ) :
    X.headDiagram l ⟶ Y.headDiagram l where
  app k := m.app (p.refl k.unop) (p.refl l)
  naturality _ _ f :=
    (m.tr_app (leOfHom f.unop) le_rfl _ _).trans (m.app_tr ..).symm

def tailsMap (p : m.Fits 1) : X.tails ⟶ Y.tails where
  app k := m.tailMap (p.refl k.unop)
  naturality _ _ f :=
    (m.tr_tailMap (leOfHom f.unop) _).trans (m.tailMap_tr ..).symm

variable {n : Y ⟶ Z} (q : n.Fits 1)

lemma isSES_tailMap (k : ℝ)
    (h : ∀ l, IsSES (m.app (p.refl k) (p.refl l)) (n.app (q.refl k) (q.refl l))) :
    IsSES (m.tailMap (p.refl k)) (n.tailMap (q.refl k)) := by
  rw [tailMap_eq p, tailMap_eq q]
  exact (IsSES.of_app (fun l => h l.unop)).map tailLimit

lemma isSES_headMap (l : ℝ)
    (h : ∀ k, IsSES (m.app (p.refl k) (p.refl l)) (n.app (q.refl k) (q.refl l))) :
    IsSES (m.headMap (p.refl l)) (n.headMap (q.refl l)) :=
  IsSES.of_isColimit (X.isColimitHead l) (Y.isColimitHead l) (Z.isColimitHead l)
    (Functor.whiskerRight (headDiagramMap p l) IP.const)
    (Functor.whiskerRight (headDiagramMap q l) IP.const)
    (fun k => (h k.unop).map IP.const)
    (fun k => m.headι_map (p.refl k.unop) (p.refl l))
    (fun k => n.headι_map (q.refl k.unop) (q.refl l))

lemma isSES_laurMap
    (h : ∀ k l, IsSES (m.app (p.refl k) (p.refl l)) (n.app (q.refl k) (q.refl l))) :
    IsSES m.laurMap n.laurMap :=
  IsSES.of_isColimit X.isColimitLaur Y.isColimitLaur Z.isColimitLaur
    (tailsMap p) (tailsMap q)
    (fun k => isSES_tailMap p q k.unop (h k.unop))
    (fun k => m.tailι_map (p.refl k.unop))
    (fun k => n.tailι_map (q.refl k.unop))

end Hom
end BSD.P4.Wide.Band

end OAI.NumberTheory.BirchSwinnertonDyer
