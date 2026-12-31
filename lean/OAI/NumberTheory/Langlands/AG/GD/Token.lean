module

public import OAI.NumberTheory.Langlands.AG.GD.Arrows
public import OAI.NumberTheory.Langlands.AG.Fluid.Cover
import OAI.NumberTheory.Langlands.AG.GD.Composition

/-!
# Groupoid tokens as a free Fluid

Objects are points, morphisms are steps with ring map included.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid Fluid.Cover Space

namespace GD
variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
  {A B C D : CommAlgCat.{0} k} {x : X A} {y : X B} {z : X C}

theorem token_aux {f g : Σ φ, G.Step φ x y}
    (h : f.1 = g.1) (e : f.2.val = g.2.val) : f = g := by
  cases f; cases g
  cases h
  exact congrArg _ (Step.ext e)

def token (G : GD X) : Fluid k where
  obj A := X A
  hom x y := Σ φ, G.Step φ x y
  id x := ⟨𝟙 _, G.step (X.map_id x)⟩
  comp f g := ⟨_, f.2.trans g.2⟩
  id_comp f := token_aux (Category.id_comp _) (by simp only [Step.trans, step, ← G.id.naturality, G.id_comp])
  comp_id f := token_aux (Category.comp_id _) (by simp [Step.trans, step])
  assoc f g h := token_aux (Category.assoc ..) (by simp [Step.trans, G.assoc])
  base f := f.1
  base_id _ := rfl
  base_comp _ _ := rfl

def label (f : G.token.hom x y) : G.arr B := f.2.val

lemma token_ext {f g : G.token.hom x y} (h : ⌊f⌋ₐ = ⌊g⌋ₐ) (e : label f = label g) :
    f = g := token_aux h e

lemma label_edge (f : G.token.hom x y) : G.Edge (label f) (X.map ⌊f⌋ₐ x) y := f.2.edge

@[simp] lemma src_label (f : G.token.hom x y) : G.src.app (label f) = X.map ⌊f⌋ₐ x :=
  (label_edge f).src

@[simp] lemma tgt_label (f : G.token.hom x y) : G.tgt.app (label f) = y := (label_edge f).tgt

lemma label_comp (f : G.token.hom x y) (g : G.token.hom y z) :
    label (f ≫ₐ g) =
      G.comp (G.arr.map ⌊g⌋ₐ (label f)) (label g) (by simp) := rfl

def jump (G : GD X) (φ : A ⟶ B) (e : X.map φ x = y) : G.token.hom x y := ⟨φ, G.step e⟩

@[simp] lemma base_jump (G : GD X) (φ : A ⟶ B) (e : X.map φ x = y) :
    ⌊G.jump φ e⌋ₐ = φ := rfl

@[simp] lemma label_jump (G : GD X) (φ : A ⟶ B) (e : X.map φ x = y) :
    label (G.jump φ e) = G.id.app y := rfl

lemma label_jump_comp (φ : A ⟶ B) (e : X.map φ x = y) (g : G.token.hom y z) :
    label (G.jump φ e ≫ₐ g) = label g := by
  simp only [label_comp, label_jump, ← G.id.naturality, G.id_comp]

private lemma inv_cancel (G : GD X) (a b : G.arr A) (h i) :
    G.comp (G.inv.app a) (G.comp a b h) i = b := by
  simpa using (G.assoc (G.inv.app a) a b (by simp) (by simp [h])).symm

set_option backward.isDefEq.respectTransparency.types false in
private lemma token_cart (f : G.token.hom x y) : Fluid.Cart f where
  lift ψ a e := by
    have m := ((label_edge f).map ψ).inv
    rw [← X.map_comp, e] at m
    let g : G.token.hom y _ := ⟨ψ, ⟨_, m.comp (label_edge a)⟩⟩
    refine ⟨g, rfl, token_ext e ?_⟩
    have r := (G.assoc (G.arr.map ψ (label f)) _ (label a)
      (by simp : _ = G.src.app (G.inv.app (G.arr.map ψ (label f))))
      (by simp [← e])).symm
    simp only [G.comp_inv, G.id_comp] at r
    exact r
  ext := by
    rintro _ _ ⟨ψ, b⟩ ⟨_, b'⟩ h eq
    cases h
    refine token_ext rfl ?_
    have r := congrArg label eq
    rw [label_comp, label_comp] at r
    exact (inv_cancel G _ _ _ (by simp)).symm.trans
      ((G.comp_congr rfl r).trans (inv_cancel G _ _ _ (by simp)))

instance : Free G.token where
  move _ φ := ⟨_, G.jump φ rfl, rfl, token_cart _⟩
  all_cart := token_cart

def Map.token {f : X ⟶ Y} (u : G.Map H f) : Diag G.token H.token where
  obj {_} {x} _ := f.app x
  arr a _ _ := ⟨_, a.2.push u⟩
  base _ _ _ := rfl
  comp a b _ _ _ := congrArg (Sigma.mk _) (u.steps.arr_comp a.2 b.2)

lemma inv_twice (G : GD X) (a : G.arr A) : G.inv.app (G.inv.app a) = a := by
  have m := G.inv_comp (G.inv.app a) (by simp)
  rw [G.tgt_inv a] at m
  exact G.cancel_right (m.trans (G.comp_inv _ (by simp)).symm)

end GD
end OAI.NumberTheory.Langlands.AG
