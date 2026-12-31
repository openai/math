module

public import OAI.NumberTheory.Langlands.AG.GD.Basic
public import OAI.NumberTheory.Langlands.AG.QC.Basic

/-!
# Equivariant quasi-coherent modules
-/

@[expose] public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k]
variable {X Y : Space k} {G : GD X} {H : GD Y}

/-- Equivariant quasi-coherent module. -/
structure EQC (G : GD X) where
  /-- Underlying QC -/
  val : QC X
  /-- Action -/
  act {A} {x y : X A} {a} (h : G.Edge a x y) : val.obj x →ₗ[A] val.obj y
  act_bij {A} {x y : X A} {a} (h : G.Edge a x y) : Function.Bijective (act h)
  act_act {A} {x y z : X A} {a b c} (h : G.Edge a x y) (i : G.Edge b y z) (j : G.Edge c x z)
      (e : G.comp a b (h.link i) = c) (v : val.obj x) : act i (act h v) = act j v
  map_act {A B} {x y : X A} {x' y' : X B} {a a'} (φ : A ⟶ B)
      (h : G.Edge a x y) (h' : G.Edge a' x' y')
      (hx : X.map φ x = x') (hy : X.map φ y = y') (e : G.arr.map φ a = a')
      (v : val.obj x) : val.map φ hy (act h v) = act h' (val.map φ hx v)

namespace EQC

/-- Equivariant morphism -/
@[ext]
structure Hom (M N : EQC G) where
  hom : M.val ⟶ N.val
  app_act {A} {x y : X A} {a} (h : G.Edge a x y) (v : M.val.obj x) :
    hom.app y (M.act h v) = N.act h (hom.app x v)

attribute [simp] Hom.app_act

instance : Category (EQC G) where
  Hom := Hom
  id _ := ⟨𝟙 _, fun _ _ => rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, by simp⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {M N P : EQC G}

@[ext] lemma hom_ext {f g : M ⟶ N} (h : f.hom = g.hom) : f = g := Hom.ext h

@[simp] lemma id_hom : (𝟙 M : M ⟶ M).hom = 𝟙 _ := rfl

@[simp] lemma comp_hom (f : M ⟶ N) (g : N ⟶ P) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Forget equivariance -/
@[simps]
def forget (G : GD X) : EQC G ⥤ QC X where
  obj := val
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Object part of equivariant pullback. Giving it a name lets Lean compare
two pullbacks without unfolding the action and its laws. -/
@[reducible] def pullObj {f : X ⟶ Y} (u : GD.Map G H f) (M : EQC H) : EQC G where
  val := (QC.pull f).obj M.val
  act h := M.act (h.push u)
  act_bij h := M.act_bij (h.push u)
  act_act h i j e v := M.act_act (h.push u) (i.push u) (j.push u)
    (by rw [← e]; exact (u.comp ..).symm) v
  map_act φ h h' hx hy e v := M.map_act φ (h.push u) (h'.push u)
    (by rw [← f.naturality,hx]) (by rw [← f.naturality,hy])
    (by rw [← u.arr.naturality,e]) v

/-- Pullback -/
def pull {f : X ⟶ Y} (u : GD.Map G H f) : EQC H ⥤ EQC G where
  obj := pullObj u
  map α := ⟨(QC.pull f).map α.hom, fun h => α.app_act (h.push u)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {f : X ⟶ Y} (u : GD.Map G H f)

@[simp] lemma pull_val (M : EQC H) : ((pull u).obj M).val = (QC.pull f).obj M.val := rfl

@[simp] lemma pull_hom {M N : EQC H} (α : M ⟶ N) :
    ((pull u).map α).hom = (QC.pull f).map α.hom := rfl

end EQC
end OAI.NumberTheory.Langlands.AG
