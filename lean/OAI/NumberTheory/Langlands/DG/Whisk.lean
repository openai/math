module

public import OAI.NumberTheory.Langlands.DG.PostH

/-!
# Whiskering arrows

These wrappers keep the endpoints of arrow types syntactically identical.
For genuinely different endpoints (e.g. associativity), we use a variant
of HEq which also ties the endpoints together.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.DG
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj
open CategoryTheory

/-- Same endpoints, same arrow. -/
inductive Aligned {C : Type*} [Category C] {x y : C} (f : x ⟶ y) :
    ∀ {z w : C}, (z ⟶ w) → Prop
  | refl : Aligned f f

namespace Aligned

variable {C D : Type*} [Category C] [Category D]
variable {x y z X Y Z u v : C} {f : x ⟶ y} {F : X ⟶ Y}

lemma eq {f' : x ⟶ y} (h : Aligned f f') : f = f' := by cases h; rfl

lemma of_eq {f' : x ⟶ y} (h : f = f') : Aligned f f' := by cases h; constructor

lemma symm (h : Aligned f F) : Aligned F f := by cases h; constructor

lemma trans {g : u ⟶ v} (h : Aligned f F) (k : Aligned F g) : Aligned f g := by cases h; exact k

lemma comp {g : y ⟶ z} {G : Y ⟶ Z} (h : Aligned f F) (k : Aligned g G) :
    Aligned (f ≫ g) (F ≫ G) := by cases h; cases k; constructor

lemma map (s : C ⥤ D) (h : Aligned f F) : Aligned (s.map f) (s.map F) := by cases h; constructor

lemma map_eq {s t : C ⥤ D} (eq : s = t) (f : x ⟶ y) : Aligned (s.map f) (t.map f) :=
  by subst t; constructor

lemma eqToHom (e : x = y) : Aligned (eqToHom e) (𝟙 y) := by cases e; constructor

lemma id (e : x = y) : Aligned (𝟙 x) (𝟙 y) := by cases e; constructor

lemma add [Preadditive C] {g : x ⟶ y} {G : X ⟶ Y}
    (h : Aligned f F) (k : Aligned g G) : Aligned (f+g) (F+G) :=
  by cases h; cases k; constructor

/-- Adjust endpoints. -/
def adjust (f : x ⟶ y) (ex : x = X) (ey : y = Y) : X ⟶ Y := ex ▸ ey ▸ f

lemma adj (f : x ⟶ y) (ex : x = X) (ey : y = Y) : Aligned (adjust f ex ey) f :=
  by subst X Y; constructor

end Aligned

universe w
variable {K : Shape} {C D : DGCat.{0}} {E : DGCat.{w}}
variable {x y z : Diag K D} {F G H : Enh D E}

/-- Precompose a morphism. -/
def preMap (x : Diag K D) (f : F ⟶ G) : F.comp x ⟶ G.comp x :=
  Aligned.adjust ((x.pre E).h.map f) rfl rfl

lemma preMap_aligned (x : Diag K D) (f : F ⟶ G) :
    Aligned (preMap x f) ((x.pre E).h.map f) := Aligned.adj _ _ _

/-- Postcompose a morphism. -/
def postMap (F : Enh D E) (u : x ⟶ y) : F.comp x ⟶ F.comp y :=
  Aligned.adjust ((F.post K).h.map u) rfl rfl

lemma postMap_aligned (F : Enh D E) (u : x ⟶ y) :
    Aligned (postMap F u) ((F.post K).h.map u) := Aligned.adj _ _ _

lemma preMap_id (x : Diag K D) (F : Enh D E) : preMap x (𝟙 F) = 𝟙 (F.comp x) := by
  apply Aligned.eq
  exact (preMap_aligned ..).trans ((.of_eq (CategoryTheory.Functor.map_id ..) : Aligned _ _).trans (.id rfl))

lemma preMap_comp (x : Diag K D) (u : F ⟶ G) (v : G ⟶ H) :
    preMap x (u ≫ v) = preMap x u ≫ preMap x v := by
  apply Aligned.eq
  refine (preMap_aligned ..).trans ((Aligned.of_eq (Functor.map_comp ..)).trans ?_)
  exact ((preMap_aligned ..).comp (preMap_aligned ..)).symm

lemma preMap_add (x : Diag K D) (u v : F ⟶ G) :
    preMap x (u + v) = preMap x u + preMap x v := by
  apply Aligned.eq
  refine (preMap_aligned ..).trans ((Aligned.of_eq (Functor.map_add ..)).trans ?_)
  exact ((preMap_aligned x u).add (preMap_aligned x v)).symm

lemma Aligned.pre {F' G' : Enh D E} {u : F ⟶ G} {u' : F' ⟶ G'}
    (x : Diag K D) (h : Aligned u u') : Aligned (preMap x u) (preMap x u') := by
  cases h; constructor

instance (x : Diag K D) (u : F ⟶ G) [IsIso u] : IsIso (preMap x u) :=
  ⟨preMap x (inv u), by rw [← preMap_comp, IsIso.hom_inv_id, preMap_id],
    by rw [← preMap_comp, IsIso.inv_hom_id, preMap_id]⟩

lemma postMap_id (F : Enh D E) (x : Diag K D) : postMap F (𝟙 x) = 𝟙 (F.comp x) := by
  apply Aligned.eq
  exact (postMap_aligned ..).trans ((.of_eq (CategoryTheory.Functor.map_id ..) : Aligned _ _).trans (.id rfl))

lemma postMap_comp (F : Enh D E) (u : x ⟶ y) (v : y ⟶ z) :
    postMap F (u ≫ v) = postMap F u ≫ postMap F v := by
  apply Aligned.eq
  refine (postMap_aligned ..).trans ((Aligned.of_eq (Functor.map_comp ..)).trans ?_)
  exact ((postMap_aligned ..).comp (postMap_aligned ..)).symm

lemma postMap_add (F : Enh D E) (u v : x ⟶ y) :
    postMap F (u + v) = postMap F u + postMap F v := by
  apply Aligned.eq
  refine (postMap_aligned ..).trans ((Aligned.of_eq (Functor.map_add ..)).trans ?_)
  exact ((postMap_aligned F u).add (postMap_aligned F v)).symm

lemma Aligned.post {x' y' : Diag K D} {u : x ⟶ y} {u' : x' ⟶ y'}
    (F : Enh D E) (h : Aligned u u') : Aligned (postMap F u) (postMap F u') := by
  cases h; constructor

instance (F : Enh D E) (u : x ⟶ y) [IsIso u] : IsIso (postMap F u) :=
  ⟨postMap F (inv u), by rw [← postMap_comp, IsIso.hom_inv_id, postMap_id],
    by rw [← postMap_comp, IsIso.inv_hom_id, postMap_id]⟩

lemma Aligned.vertex {x y x' y' : Diag K E} {u : x ⟶ y} {v : x' ⟶ y'}
    (h : Aligned u v) (i : K.Obj) : Aligned (atV u i) (atV v i) :=
  by cases h; constructor

lemma atV_preMap (x : Diag K D) (u : F ⟶ G) (i : K.Obj) :
    atV (preMap x u) i = atV u (x.ob i) := by
  apply Aligned.eq
  exact ((preMap_aligned ..).vertex _).trans (.of_eq (atV_pre x u i))

lemma atV_postMap (F : Enh D E) (u : x ⟶ y) (i : K.Obj) :
    atV (postMap F u) i = F.h.map (atV u i) := by
  apply Aligned.eq
  exact ((postMap_aligned ..).vertex _).trans (.of_eq (atV_post_enh F u i))

lemma post_pre_comm (f : F ⟶ G) (u : x ⟶ y) :
    postMap F u ≫ preMap y f = preMap x f ≫ postMap G u := by
  apply Aligned.eq
  refine ((postMap_aligned ..).comp (preMap_aligned ..)).trans ?_
  refine (Aligned.of_eq (interchange f u)).trans ?_
  exact ((preMap_aligned ..).comp (postMap_aligned ..)).symm

section Align
universe u v
variable {U : DGCat.{u}} {V : DGCat.{v}} {a b : U.Obj}

lemma Aligned.strict {s t : Strict U V} (h : s = t) (f : a ⟶ b) :
    Aligned (s.h.map f) (t.h.map f) := by cases h; constructor

lemma Aligned.enh {s t : Enh D E} (h : s = t) {i j : D.Obj} (f : i ⟶ j) :
    Aligned (s.h.map f) (t.h.map f) := by cases h; constructor

lemma Aligned.comp_strict (t : Strict V E) (s : Strict U V) (f : a ⟶ b) :
    Aligned ((t.comp s).h.map f) (t.h.map (s.h.map f)) :=
  .of_eq (Strict.comp_h_map ..)

lemma Aligned.comp_enh (t : Enh D E) (s : Enh C D) {i j : C.Obj} (f : i ⟶ j) :
    Aligned ((t.comp s).h.map f) (t.h.map (s.h.map f)) :=
  .of_eq (DGCat.Obj.comp_h_map ..)

end Align

lemma preMap_preMap (x : Diag K C) (s : Enh C D) (f : F ⟶ G) :
    Aligned (preMap (s.comp x) f) (preMap x (preMap s f)) :=
  (preMap_aligned ..).trans <| (Aligned.strict (s.comp_pre x E) f).trans <|
    (Aligned.comp_strict ..).trans <| ((preMap_aligned ..).trans
      ((preMap_aligned ..).map _)).symm

lemma postMap_postMap (F : Enh D E) (s : Enh C D) {x y : Diag K C} (f : x ⟶ y) :
    Aligned (postMap (F.comp s) f) (postMap F (postMap s f)) :=
  (postMap_aligned ..).trans <| (Aligned.enh (F.comp_post s K) f).trans <|
    (Aligned.comp_enh ..).trans <| ((postMap_aligned ..).trans
      ((postMap_aligned ..).map _)).symm

lemma postMap_preMap (F : Enh D C) {K' : Shape} (r : K'.Hom K) (f : x ⟶ y) :
    Aligned ((r.pull C).h.map (postMap F f)) (postMap F ((r.pull D).h.map f)) := by
  have h := F.pull_post r
  rw [← Strict.enh_comp] at h
  refine ((postMap_aligned ..).map _).trans ?_
  refine ((Aligned.of_eq (Strict.enh_h_map ..)).symm.trans <| (Aligned.comp_enh ..).symm.trans
    (Aligned.enh h f)).trans ?_
  exact (Aligned.comp_enh ..).trans (((Aligned.of_eq (Strict.enh_h_map ..)).map _).trans
    (postMap_aligned ..).symm)

lemma preMap_postMap {B : DGCat.{0}} (F : Enh D B) (x : Diag K C) {s t : Enh C D} (f : s ⟶ t) :
    Aligned (preMap x (postMap F f)) (postMap F (preMap x f)) :=
  (preMap_aligned ..).trans <| (postMap_preMap F x.barMap f).trans <|
    ((preMap_aligned ..).post F).symm

lemma preMap_eta (f : F ⟶ G) :
    Aligned (preMap D.eta f) f :=
  (preMap_aligned ..).trans ((Aligned.strict (DGCat.Obj.eta_pre ..) f).trans <|
    .of_eq (Strict.id_h_map ..))

lemma postMap_eta (f : x ⟶ y) :
    Aligned (postMap D.eta f) f :=
  (postMap_aligned ..).trans ((Aligned.enh (DGCat.Obj.eta_post ..) f).trans <|
    .of_eq (DGCat.eta_h_map ..))

end OAI.NumberTheory.Langlands.DG
