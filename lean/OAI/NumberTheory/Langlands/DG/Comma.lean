module

public import OAI.NumberTheory.Langlands.DG.IsComma.CommaAPI
public import OAI.NumberTheory.Langlands.DG.Collage
public import OAI.NumberTheory.Langlands.DG.ArrowDiag
public import OAI.NumberTheory.Langlands.DG.Data
public import OAI.NumberTheory.Langlands.DG.Weak

/-!
# Comma dg category of strict functors

Modeled by the arrow category in their rectangular collage, restricting
the vertices to come from the two respective categories. Universe
depends only on the sources.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory
-- The projections here transport through multiple reindexings of dg
-- categories. Unfolding declared constants earlier reduces elaboration cost.
set_option backward.isDefEq.lazyProjDelta false

universe u v w w'

variable {C : DGCat.{u}} {D : DGCat.{v}} {E : DGCat.{w}}
    (F : Strict C E) (G : Strict D E)

namespace Comma

structure Data where
  x : C.Obj
  y : D.Obj
  info : MCData arrow (Collage.cat F G) (arrow.pair (.inl x) (.inr y))

def pack (X : Data F G) : Diag arrow (Collage.cat F G) := X.info.out

end Comma

def comma : DGCat.{max u v} := (arrow ⤇ Collage.cat F G).reindex (Comma.pack F G)

namespace Comma

def inc : Strict (comma F G) (arrow ⤇ Collage.cat F G) := DGCat.reindexι _ _

def p : Strict (comma F G) C where
  obj X := X.x
  map {X Y} := (vert (Collage.cat F G) (K := arrow) false).map
    (X := pack F G X) (Y := pack F G Y)
  map_id _ := (vert _ (K := arrow) false).map_id _
  map_comp _ _ := (vert _ (K := arrow) false).map_comp _ _

def q : Strict (comma F G) D where
  obj X := X.y
  map {X Y} := (vert (Collage.cat F G) (K := arrow) true).map
    (X := pack F G X) (Y := pack F G Y)
  map_id _ := (vert _ (K := arrow) true).map_id _
  map_comp _ _ := (vert _ (K := arrow) true).map_comp _ _

lemma vert₁ : (vert _ (K := arrow) false).comp (inc F G) = (Collage.left F G).comp (p F G) := rfl
lemma vert₂ : (vert _ (K := arrow) true).comp (inc F G) = (Collage.right F G).comp (q F G) := rfl

def arr (X : (comma F G).Obj) :
    F.obj ((p F G).obj X) ⟶ G.obj ((q F G).obj X) := (pack F G X).arr

def obj {x y} (f : F.obj x ⟶ G.obj y) : (comma F G).Obj :=
  ⟨x, y, Diag.asData (arrow.mk (D := Collage.cat F G) (A := .inl x) (B := .inr y) f)⟩

lemma arr_obj {x y} (f : F.obj x ⟶ G.obj y) : arr F G (obj F G f) = f :=
  arrow.mk_arr (D := Collage.cat F G) (A := .inl x) (B := .inr y) f

lemma pack_range (A : Diag arrow (Collage.cat F G)) (x y)
    (l : A.ob false = .inl x) (r : A.ob true = .inr y) :
    ∃ X, pack F G X = A := by
  have e : A.ob = arrow.pair (.inl x) (.inr y) := funext (arrow.pair l r)
  rcases A with ⟨v, t, d, h, u, m⟩
  change v = _ at e
  cases e
  exact ⟨⟨_, _, ⟨t,d,h,u,m⟩⟩, rfl⟩

private lemma square {X Y : (comma F G).Obj}
    (a : (p F G).obj X ⟶ (p F G).obj Y)
    (b : (q F G).obj X ⟶ (q F G).obj Y) :
    (arr F G X ≫ G.h.map b = F.h.map a ≫ arr F G Y) ↔
    ((pack F G X).arr ≫ (show _ ⟶ (pack F G Y).ob true from b) =
      (show (pack F G X).ob false ⟶ (pack F G Y).ob false from a) ≫ (pack F G Y).arr) := by
  obtain ⟨_, rfl⟩ := C.π_surjective a
  obtain ⟨_, rfl⟩ := D.π_surjective b
  rfl

theorem isComma : IsComma F G (p F G) (q F G) (arr F G) where
  natural {X Y} f := (square F G ..).mpr (arrow.naturality (X := pack F G X) (Y := pack F G Y) f)
  essSurj e := by
    refine ⟨obj F G e, .refl _, .refl _, ?_⟩
    erw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id, arr_obj]
  full _ _ w := arrow.full _ _ _ _ ((square F G ..).mp w)
  iso {X Y} f a b := by
    obtain ⟨⟨g,hg⟩⟩ := arrow.isIso (X := pack F G X) (Y := pack F G Y) (f := f)
      (by obtain ⟨⟨_,e⟩⟩ := a; exact ⟨⟨_,e⟩⟩)
      (by obtain ⟨⟨_,e⟩⟩ := b; exact ⟨⟨_,e⟩⟩)
    exact ⟨⟨g,hg⟩⟩

lemma square_lift_iso (X : (comma F G).Obj) {x y}
    (a : C.Z ((p F G).obj X) x) (b : D.Z ((q F G).obj X) y)
    (ha : IsIso (C.π a)) (hb : IsIso (D.π b)) :
    ∃ (Y : (comma F G).Obj) (u : (comma F G).Z X Y), IsIso ((comma F G).π u) ∧
      ((p F G).obj Y = x ∧ (p F G).zmap u ≍ a) ∧ ((q F G).obj Y = y ∧ (q F G).zmap u ≍ b) := by
  let g : F.obj x ⟶ G.obj y := inv (F.h.map (C.π a)) ≫ arr F G X ≫ G.h.map (D.π b)
  let Y := obj F G g
  have w : arr F G X ≫ G.h.map (D.π b) = F.h.map (C.π a) ≫ (show F.obj x ⟶ G.obj y from arr F G Y) := by
    exact ((congrArg (fun h : F.obj x ⟶ G.obj y => F.h.map (C.π a) ≫ h)
      (show (arr F G Y : F.obj x ⟶ G.obj y) = g from arr_obj ..)).trans
      (IsIso.hom_inv_id_assoc _ _)).symm
  obtain ⟨f, af, bf⟩ := (isComma F G).full (X := X) (Y := Y) (C.π a) (D.π b) w
  have hf : IsIso f := (isComma F G).iso f (by rw [af]; exact ha) (by rw [bf]; exact hb)
  obtain ⟨u, e, t⟩ := arrowGraph.exists_z_of_π (f := pack F G X) (g := pack F G Y) f
    (arrow.pair a b) (arrow.pair af.symm bf.symm)
  refine ⟨Y,u,?_,⟨rfl,heq_of_eq (t false)⟩,rfl,heq_of_eq (t true)⟩
  change (comma F G).π (X := X) (Y := Y) u = f at e
  exact e.symm ▸ hf

private lemma vert_surj {M : DGCat} (X Y : Diag arrow M) (i) :
    Function.Surjective (@Strict.map _ _ (vert M i) X Y) := by
  intro f
  induction f using Gr.induction with
  | add a b hi hj =>
    obtain ⟨x,rfl⟩ := hi
    obtain ⟨y,rfl⟩ := hj
    exact ⟨x+y, map_add _ _ _⟩
  | pure n f d =>
    classical
    let a := Function.update (β := fun j => M.hom (X.ob j) (Y.ob j)) (fun _ => 0) i f
    obtain ⟨x, _, h, _⟩ := arrowGraph.exists_hom (f := X) (g := Y) n a (fun _ => 0)
      (fun j => by
        by_cases he : j = i
        · cases he; simpa [a]
        · simp [a, he])
      (fun _ => Deg.zero ..)
    exact ⟨x, by simpa [a] using h i⟩

theorem p_fib : (p F G).Fib where
  surj X Y := vert_surj (pack F G X) (pack F G Y) false
  lift {X} _ a ha := by
    obtain ⟨_, _, h, l, _⟩ := square_lift_iso F G X a (D.zid _) ha (by rw [DGCat.π_zid]; infer_instance)
    exact ⟨_, _, h, l⟩

theorem q_fib : (q F G).Fib where
  surj X Y := vert_surj (pack F G X) (pack F G Y) true
  lift {X} _ a ha := by
    obtain ⟨_, _, h, _, r⟩ := square_lift_iso F G X (C.zid _) a (by rw [DGCat.π_zid]; infer_instance) ha
    exact ⟨_, _, h, r⟩

end Comma
end OAI.NumberTheory.Langlands.DG
