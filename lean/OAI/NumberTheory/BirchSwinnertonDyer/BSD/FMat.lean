module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bimod.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Kronecker

/-!
Bimodules on controlled projectives can be constructed on free shapes.
A bimodule on free shapes (raw Good matrices, before passing to the
precision quotient) annihilating the precision ideal extends to projectives.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log

variable {I : Type*} {R : I → Type*} [∀ i, Ring (R i)]

/-- Category with shapes as objects and good matrix families as arrows. -/
structure FMat (C : Control R) where
  n : I → Shape
  size : C.Size n

variable {C : Control R}

namespace FMat

structure Hom (X Y : FMat C) where
  mat : MF R Y.n X.n
  good : C.Good mat

instance : CategoryStruct (FMat C) where
  Hom := Hom
  id X := ⟨1, C.good_one X.size⟩
  comp f g := ⟨g.mat * f.mat, g.good.mul f.good⟩

namespace Hom

variable {X Y Z : FMat C}

@[ext] theorem ext {f g : X ⟶ Y} (h : f.mat = g.mat) : f = g := by
  cases f; cases g; congr

@[simp] theorem id_mat (X : FMat C) : mat (𝟙 X) = 1 := rfl
@[simp] theorem comp_mat (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).mat = g.mat * f.mat := rfl

end Hom

instance : Category (FMat C) where
  id_comp _ := Hom.ext (MF.mul_one _)
  comp_id _ := Hom.ext (MF.one_mul _)
  assoc _ _ _ := Hom.ext (MF.mul_assoc ..).symm

instance : Preadditive (FMat C) where
  homGroup X Y :=
   let _ : Zero (X ⟶ Y) := ⟨⟨0, C.good_zero Y.size X.size⟩⟩
   let _ : Add (X ⟶ Y) := ⟨fun f g => ⟨f.mat + g.mat, f.good.add g.good⟩⟩
   let _ : Neg (X ⟶ Y) := ⟨fun f => ⟨-f.mat, f.good.neg⟩⟩
   {
    sub := fun f g => ⟨f.mat - g.mat, f.good.sub g.good⟩
    add_assoc _ _ _ := Hom.ext (add_assoc ..)
    zero_add _ := Hom.ext (zero_add _)
    add_zero _ := Hom.ext (add_zero _)
    neg_add_cancel _ := Hom.ext (neg_add_cancel _)
    sub_eq_add_neg _ _ := Hom.ext (sub_eq_add_neg ..)
    add_comm _ _ := Hom.ext (add_comm ..)
    nsmul := nsmulRec
    zsmul := zsmulRec
  }
  add_comp _ _ _ _ _ _ := Hom.ext (MF.mul_add ..)
  comp_add _ _ _ _ _ _ := Hom.ext (MF.add_mul ..)

namespace Hom

variable {X Y : FMat C}

@[simp] theorem zero_mat : mat (0 : X ⟶ Y) = 0 := rfl
@[simp] theorem add_mat (f g : X ⟶ Y) : (f+g).mat = f.mat + g.mat := rfl
@[simp] theorem sub_mat (f g : X ⟶ Y) : (f-g).mat = f.mat - g.mat := rfl
@[simp] theorem neg_mat (f : X ⟶ Y) : (-f).mat = -f.mat := rfl

end Hom
end FMat

abbrev Proj.format (X : Proj C) : FMat C := ⟨X.n, X.size⟩

def Proj.frameE (X : Proj C) : X.format ⟶ X.format := ⟨X.e, X.good⟩

noncomputable def Proj.frame {X Y : Proj C} (f : X ⟶ Y) : X.format ⟶ Y.format :=
  ⟨f.mat, f.good⟩

namespace Reindex
variable {J : Type*} {f : J → I} {D : Control (fun j => R (f j))} (r : Reindex C f D)

@[instance_reducible] def fmat : FMat C ⥤ FMat D where
  obj X := ⟨_, r.size X.size⟩
  map a := ⟨_, r.good a.good⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : r.fmat.Additive where
  map_add := by intros; rfl

end Reindex

namespace Kronecker
variable {D E : Control R} (k : Kronecker C D E)
variable {X Y Z : FMat C} {U V W : FMat D}

abbrev fobj (X : FMat C) (U : FMat D) : FMat E :=
  ⟨_, k.size X.size U.size⟩

abbrev fmap (a : X ⟶ Y) (b : U ⟶ V) : k.fobj X U ⟶ k.fobj Y V :=
  ⟨_, k.good a.good b.good⟩

@[simp] theorem fmap_id : k.fmap (𝟙 X) (𝟙 U) = 𝟙 (k.fobj X U) :=
  FMat.Hom.ext MF.one_kron_one

theorem fmap_comp (a : X ⟶ Y) (b : Y ⟶ Z) (c : U ⟶ V) (d : V ⟶ W) :
    k.fmap (a ≫ b) (c ≫ d) = k.fmap a c ≫ k.fmap b d :=
  FMat.Hom.ext (MF.kron_mul _ _ _ _ (k.commute a.good d.good)).symm

@[simp] theorem fmap_add_left (a b : X ⟶ Y) (c : U ⟶ V) :
    k.fmap (a+b) c = k.fmap a c + k.fmap b c :=
  FMat.Hom.ext (MF.add_kron ..)

@[simp] theorem fmap_add_right (a : X ⟶ Y) (b c : U ⟶ V) :
    k.fmap a (b+c) = k.fmap a b + k.fmap a c :=
  FMat.Hom.ext (MF.kron_add ..)

@[instance_reducible] def fmatLeft (U : FMat D) : FMat C ⥤ FMat E where
  obj X := k.fobj X U
  map a := k.fmap a (𝟙 U)
  map_id _ := k.fmap_id
  map_comp _ _ := by rw [← k.fmap_comp, Category.id_comp]

@[instance_reducible] def fmatRight (X : FMat C) : FMat D ⥤ FMat E where
  obj U := k.fobj X U
  map b := k.fmap (𝟙 X) b
  map_id _ := k.fmap_id
  map_comp _ _ := by rw [← k.fmap_comp, Category.id_comp]

instance : (k.fmatLeft U).Additive where
  map_add := by intros; exact k.fmap_add_left ..

instance : (k.fmatRight X).Additive where
  map_add := by intros; exact k.fmap_add_right ..

end Kronecker

end BSD.Log

noncomputable section

namespace BSD.Bimod
open Log

variable {I : Type*} {R : I → Type*} [∀ i, Ring (R i)]
variable {C : Control R} (B : Bimod (FMat C))

/-- Invariance under precision. -/
structure Precise : Prop where
  pre {X Y Z : FMat C} {f g : X ⟶ Y} : C.Rel f.mat g.mat →
    ∀ a : B.Hom Y Z, B.pre f a = B.pre g a
  post {X Y Z : FMat C} {f g : Y ⟶ Z} : C.Rel f.mat g.mat →
    ∀ a : B.Hom X Y, B.post a f = B.post a g

def cornerGroup (X Y : Log.Proj C) : AddSubgroup (B.Hom X.format Y.format) where
  carrier := { a | B.pre X.frameE a = a ∧ B.post a Y.frameE = a }
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨by rw [pre_add,ha,hb], by rw [add_post,ha',hb']⟩
  neg_mem' := by
    rintro a ⟨ha,ha'⟩
    exact ⟨by rw [pre_neg,ha], by rw [neg_post,ha']⟩

@[instance_reducible] def projs (h : B.Precise) : Bimod (Log.Proj C) where
  Hom X Y := B.cornerGroup X Y
  pre f a := ⟨B.pre (Log.Proj.frame f) a.val,
    by exact ⟨by rw [← comp_pre]; exact h.pre f.right _,
              by rw [pre_post, a.property.2]⟩⟩
  post a f := ⟨B.post a.val (Log.Proj.frame f),
    by exact ⟨by rw [← pre_post, a.property.1],
              by rw [post_post]; exact h.post f.left _⟩⟩
  id_pre a := Subtype.ext ((h.pre (Log.Proj.Hom.rel_mat_id _) _).trans a.property.1)
  post_id a := Subtype.ext ((h.post (Log.Proj.Hom.rel_mat_id _) _).trans a.property.2)
  pre_post _ _ _ := Subtype.ext (B.pre_post ..)
  pre_add _ _ _ := Subtype.ext (B.pre_add ..)
  add_post _ _ _ := Subtype.ext (B.add_post ..)
  comp_pre f g a := Subtype.ext <| by
    change B.pre _ _ = B.pre _ (B.pre _ _)
    rw [← comp_pre]
    exact h.pre (Log.Proj.Hom.rel_mat_comp f g) _
  post_post a f g := Subtype.ext <| by
    change B.post (B.post _ _) _ = B.post _ _
    rw [post_post]
    exact h.post (Log.Proj.Hom.rel_mat_comp f g).symm _
  add_pre f g a := Subtype.ext <| by
    change B.pre _ _ = B.pre _ _ + B.pre _ _
    rw [← add_pre]
    exact h.pre (Log.Proj.Hom.rel_mat_add f g) _
  post_add a f g := Subtype.ext <| by
    change B.post _ _ = B.post _ _ + B.post _ _
    rw [← post_add]
    exact h.post (Log.Proj.Hom.rel_mat_add f g) _

variable (h : B.Precise) {X Y Z : Log.Proj C}

theorem projs_pre_val (f : X ⟶ Y) (a : (B.projs h).Hom Y Z) :
    ((B.projs h).pre f a).val = B.pre (Log.Proj.frame f) a.val := rfl

theorem projs_post_val (a : (B.projs h).Hom X Y) (f : Y ⟶ Z) :
    ((B.projs h).post a f).val = B.post a.val (Log.Proj.frame f) := rfl

variable {B}

/-- Reindexing lifts to projectives. -/
@[instance_reducible] def Map.projs {J : Type*} {f : J → I} {D : Control (fun j => R (f j))}
    {E : Bimod (FMat D)} {r : Reindex C f D}
    (m : Map B E r.fmat) (h : B.Precise) (k : E.Precise) :
    Map (B.projs h) (E.projs k) r.functor where
  edge {X Y} a := ⟨m.edge a.val, by
    constructor
    · change E.pre (r.fmat.map X.frameE) _ = _
      rw [← m.pre, a.property.1]
    · change E.post _ (r.fmat.map Y.frameE) = _
      rw [← m.post, a.property.2]⟩
  add _ _ := Subtype.ext (m.add ..)
  pre f a := Subtype.ext <| by
    change m.edge (B.pre (Log.Proj.frame f) a.val) = E.pre (Log.Proj.frame (r.functor.map f)) (m.edge a.val)
    rw [m.pre]
    exact k.pre (r.rel_mat_map f).symm _
  post a f := Subtype.ext <| by
    change m.edge (B.post a.val (Log.Proj.frame f)) = E.post (m.edge a.val) (Log.Proj.frame (r.functor.map f))
    rw [m.post]
    exact k.post (r.rel_mat_map f).symm _

/-- Kronecker products lift to projectives. -/
@[instance_reducible] def Map₂.projs {D E : Control R} {L : Bimod (FMat D)} {M : Bimod (FMat E)}
    {t : Kronecker C D E} (m : Map₂ B L M t.fobj t.fmap)
    (h : B.Precise) (k : L.Precise) (l : M.Precise) :
    Map₂ (B.projs h) (L.projs k) (M.projs l) t.obj t.map where
  edge {X Y U V} a b := ⟨m.edge a.val b.val, by
    constructor
    · change M.pre (t.fmap X.frameE U.frameE) _ = _
      rw [← m.pre, a.property.1, b.property.1]
    · change M.post _ (t.fmap Y.frameE V.frameE) = _
      rw [← m.post, a.property.2, b.property.2]⟩
  add_left _ _ _ := Subtype.ext (m.add_left ..)
  add_right _ _ _ := Subtype.ext (m.add_right ..)
  pre f a g b := Subtype.ext <| by
    change m.edge (B.pre (Log.Proj.frame f) a.val) (L.pre (Log.Proj.frame g) b.val) =
      M.pre (Log.Proj.frame (t.map f g)) (m.edge a.val b.val)
    rw [m.pre]
    exact l.pre (t.rel_mat_map f g).symm _
  post a f b g := Subtype.ext <| by
    change m.edge (B.post a.val (Log.Proj.frame f)) (L.post b.val (Log.Proj.frame g)) =
      M.post (m.edge a.val b.val) (Log.Proj.frame (t.map f g))
    rw [m.post]
    exact l.post (t.rel_mat_map f g).symm _

end BSD.Bimod

end
end OAI.NumberTheory.BirchSwinnertonDyer
