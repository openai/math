module

public import OAI.NumberTheory.Langlands.DG.DGVertex
import OAI.NumberTheory.Langlands.DG.Linear

/-!
# Shorthand for diagram morphism components
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

variable {K : Shape} {D : DGCat} {X Y Z : Diag K D}

/-- A diagram morphism's component at a vertex. -/
def atV (f : X ⟶ Y) (i) : X.ob i ⟶ Y.ob i :=
  (vert D i).h.map f

lemma vert_h_map (f : X ⟶ Y) (i : K.Obj) : (vert D i).h.map f = atV f i := rfl

@[simp] lemma atV_id (X : Diag K D) (i) : atV (𝟙 X) i = 𝟙 (X.ob i) :=
  (vert D i).h.map_id X

@[simp] lemma atV_comp (f : X ⟶ Y) (g : Y ⟶ Z) (i) :
    atV (f ≫ g) i = atV f i ≫ atV g i :=
  (vert D i).h.map_comp f g

@[simp] lemma atV_zero (i) : atV (0 : X ⟶ Y) i = 0 :=
  (vert D i).h.map_zero ..

@[simp] lemma atV_add (f g : X ⟶ Y) (i) :
    atV (f + g) i = atV f i + atV g i :=
  (vert D i).h.map_add ..

@[simp] lemma atV_neg (f : X ⟶ Y) (i) : atV (-f) i = -atV f i :=
  (vert D i).h.map_neg ..

@[simp] lemma atV_sub (f g : X ⟶ Y) (i) :
    atV (f - g) i = atV f i - atV g i :=
  (vert D i).h.map_sub ..

@[simp] lemma atV_π (x : (K ⤇ D).Z X Y) (i) :
    atV ((K ⤇ D).π x) i = D.π ((vert D i).zmap x) :=
  (vert D i).h_map_π x

instance (f : X ⟶ Y) [IsIso f] (i) : IsIso (atV f i) :=
  inferInstanceAs (IsIso ((vert D i).h.map f))

/-- Vertex component of an isomorphism. -/
def isoV (e : X ≅ Y) (i) : X.ob i ≅ Y.ob i :=
  (vert D i).h.mapIso e

@[simp] lemma isoV_hom (e : X ≅ Y) (i) : (isoV e i).hom = atV e.hom i := rfl

@[simp] lemma isoV_inv (e : X ≅ Y) (i) : (isoV e i).inv = atV e.inv i := rfl

@[reassoc (attr := simp)]
lemma atV_hom_inv_id (e : X ≅ Y) (i) : atV e.hom i ≫ atV e.inv i = 𝟙 _ :=
  (isoV e i).hom_inv_id

@[reassoc (attr := simp)]
lemma atV_inv_hom_id (e : X ≅ Y) (i) : atV e.inv i ≫ atV e.hom i = 𝟙 _ :=
  (isoV e i).inv_hom_id

@[reassoc] lemma atV_naturality (f : X ⟶ Y) {i j} {a : K.edge i j} (ha : K.Arrow a) :
    X.arm ha ≫ atV f j = atV f i ≫ Y.arm ha :=
  Diag.arm_naturality f ha

end OAI.NumberTheory.Langlands.DG
