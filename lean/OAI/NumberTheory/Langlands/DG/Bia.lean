module

public import OAI.NumberTheory.Langlands.DG.Shape.Hom.TensorMap
public import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor
public import OAI.NumberTheory.Langlands.DG.CurryNat

/-!
# Enhanced bifunctors

Modelled as diagrams on tensor of bar shapes; their slices commute
on the homotopy category by a general square principle.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

universe u

variable {K L : Shape} {D : DGCat}

theorem atV_curry_arm (f : Diag (K.tensor L) D)
    {i i'} {a : K.edge i i'} (h : K.Arrow a) (j : L.Obj) :
    atV (((curry K L D).obj f).arm h) j =
      (((K.inl j).pull D).obj f).arm h := by
  have e : ((vert D j).post K).obj ((curry K L D).obj f) =
      ((K.inl j).pull D).obj f :=
    congrArg (fun F => F.obj f) (post_vert_curry K L D j)
  refine (((vert D j).post_arm ((curry K L D).obj f) h).symm).trans ?_
  have all {f g : Diag K D} (e : f = g) : HEq (f.arm h) (g.arm h) := by cases e; rfl
  exact eq_of_heq (all e)

/-- The grid of slice arrows commutes. -/
theorem square_arm (f : Diag (K.tensor L) D)
    {i i'} {a : K.edge i i'} (h : K.Arrow a)
    {j j'} {b : L.edge j j'} (k : L.Arrow b) :
    (((K.inl j).pull D).obj f).arm h ≫ (((L.inr i').pull D).obj f).arm k =
      (((L.inr i).pull D).obj f).arm k ≫ (((K.inl j').pull D).obj f).arm h := by
  rw [← atV_curry_arm, ← atV_curry_arm]
  exact (atV_naturality (((curry K L D).obj f).arm h) k).symm

/-- Enhanced bifunctor. Slices functorial. -/
abbrev Bia (A B : DGCat.{0}) (C : DGCat) :=
  Diag (A.bar.tensor B.bar) C

namespace Bia

variable {A B : DGCat.{0}} {C : DGCat.{u}}
variable (F : Bia A B C) {X X' X'' : A.Obj} {Y Y' Y'' : B.Obj}

@[instance_reducible]
def obj (X : A.Obj) (Y : B.Obj) : C.Obj := F.ob (X, Y)

/-- Fix left argument. -/
@[instance_reducible]
def left (X : A.Obj) : Enh B C :=
  ((B.bar.inr (K := A.bar) X).pull C).obj F

/-- Fix right argument. -/
@[instance_reducible]
def right (Y : B.Obj) : Enh A C :=
  ((A.bar.inl (L := B.bar) Y).pull C).obj F

@[reassoc]
theorem swap_map (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.left X).h.map g ≫ (F.right Y').h.map f =
    (F.right Y).h.map f ≫ (F.left X').h.map g := by
  obtain ⟨a, rfl⟩ := A.π_surjective f
  obtain ⟨b, rfl⟩ := B.π_surjective g
  exact (square_arm F (A.arrow_single a) (B.arrow_single b)).symm

def map (f : X ⟶ X') (g : Y ⟶ Y') : F.obj X Y ⟶ F.obj X' Y' :=
  (F.right Y).h.map f ≫ (F.left X').h.map g

theorem map_left (X : A.Obj) (g : Y ⟶ Y') :
    F.map (𝟙 X) g = (F.left X).h.map g := by
  unfold map
  rw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

theorem map_right (Y : B.Obj) (f : X ⟶ X') :
    F.map f (𝟙 Y) = (F.right Y).h.map f := by
  unfold map
  rw [CategoryTheory.Functor.map_id]
  exact Category.comp_id _

theorem map_id (X Y) : F.map (𝟙 X) (𝟙 Y) = 𝟙 (F.obj X Y) :=
  (map_left ..).trans (CategoryTheory.Functor.map_id ..)

theorem map_comp (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    F.map (f ≫ f') (g ≫ g') = F.map f g ≫ F.map f' g' := by
  unfold map
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, swap_map_assoc]

theorem map_add_left (f f' : X ⟶ X') (g : Y ⟶ Y') :
    F.map (f + f') g = F.map f g + F.map f' g := by
  unfold map; rw [Functor.map_add, Preadditive.add_comp]

theorem map_add_right (f : X ⟶ X') (g g' : Y ⟶ Y') :
    F.map f (g + g') = F.map f g + F.map f g' := by
  unfold map; rw [Functor.map_add, Preadditive.comp_add]

variable {F} {G : Bia A B C}

theorem nat (α : F ⟶ G) (f : X ⟶ X') (g : Y ⟶ Y') :
    F.map f g ≫ atV α (X', Y') = atV α (X,Y) ≫ G.map f g := by
  have l := atV_nat ((((B.bar.inr (K := A.bar) X').pull C).h.map α)) g
  have r := atV_nat ((((A.bar.inl (L := B.bar) Y).pull C).h.map α)) f
  rw [atV_pull, atV_pull] at l r
  unfold map
  rw [Category.assoc]
  exact (congrArg (_ ≫ ·) l).trans <| (Category.assoc ..).symm.trans <|
    (congrArg (· ≫ _) r).trans (Category.assoc ..)

variable (F)

/-- Apply externally to two diagrams. -/
@[instance_reducible]
def box (x : Diag K A) (y : Diag L B) : Diag (K.tensor L) C :=
  ((x.barMap.tensor y.barMap).pull C).obj F

theorem box_ob (x : Diag K A) (y : Diag L B) (i : (K.tensor L).Obj) :
    (F.box x y).ob i = F.obj (x.ob i.1) (y.ob i.2) := rfl

theorem box_inr (x : Diag K A) (y : Diag L B) (i : K.Obj) :
    ((L.inr i).pull C).obj (F.box x y) = (F.left (x.ob i)).comp y := by
  rw [box, ← Strict.comp_obj, ← Shape.Hom.comp_pull, Shape.Hom.tensor_inr,
    Shape.Hom.comp_pull, Strict.comp_obj]
  rfl

theorem box_inl (x : Diag K A) (y : Diag L B) (j : L.Obj) :
    ((K.inl j).pull C).obj (F.box x y) = (F.right (y.ob j)).comp x := by
  rw [box, ← Strict.comp_obj, ← Shape.Hom.comp_pull, Shape.Hom.tensor_inl,
    Shape.Hom.comp_pull, Strict.comp_obj]
  rfl

variable {A' B' : DGCat.{0}} (s : Enh A' A) (t : Enh B' B)

/-- Precomposition. -/
@[instance_reducible]
def bpre : Bia A' B' C := F.box s t

theorem bpre_left (X : A'.Obj) :
    (F.bpre s t).left X = (F.left (s.ob X)).comp t :=
  box_inr ..

theorem bpre_right (Y : B'.Obj) :
    (F.bpre s t).right Y = (F.right (t.ob Y)).comp s :=
  box_inl ..

private theorem heq_map {f g : Enh A C} (e : f = g) (h : X ⟶ X') :
    HEq (f.h.map h) (g.h.map h) := by cases e; rfl

theorem bpre_map {X X' : A'.Obj} {Y Y' : B'.Obj} (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.bpre s t).map f g = F.map (s.h.map f) (t.h.map g) := by
  have h := eq_of_heq (heq_map (F.bpre_right s t Y) f)
  have k := eq_of_heq (heq_map (F.bpre_left s t X') g)
  rw [DGCat.Obj.comp_h_map] at h k
  rw [map, h, k]
  rfl

variable {E : DGCat.{0}} (H : Bia A B E) (r : Enh E C)

/-- Postcomposition. -/
@[instance_reducible]
def bpost : Bia A B C := r.comp H

theorem bpost_left (X : A.Obj) :
    (H.bpost r).left X = r.comp (H.left X) :=
  DGCat.Obj.pull_comp ..

theorem bpost_right (Y : B.Obj) :
    (H.bpost r).right Y = r.comp (H.right Y) :=
  DGCat.Obj.pull_comp ..

theorem bpost_map (f : X ⟶ X') (g : Y ⟶ Y') :
    (H.bpost r).map f g = r.h.map (H.map f g) := by
  have h := eq_of_heq (heq_map (H.bpost_right r Y) f)
  have k := eq_of_heq (heq_map (H.bpost_left r X') g)
  rw [DGCat.Obj.comp_h_map] at h k
  rw [map, h, k]
  exact (r.h.map_comp ..).symm

end Bia

end OAI.NumberTheory.Langlands.DG
