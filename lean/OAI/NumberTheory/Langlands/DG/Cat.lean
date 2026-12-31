module

public import OAI.NumberTheory.Langlands.DG.Basic
public import OAI.NumberTheory.Langlands.TriCat

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

universe u v w

open CategoryTheory

/-- DG category over ℚ. `comp g f` reads right-to-left.
Use `D.Obj` as the object type of its homotopy category. -/
structure DGCat where
  Obj : Type u
  hom : Obj → Obj → Ch
  id (X) : hom X X
  comp {X Y Z} : hom Y Z →ₗ[ℚ] hom X Y →ₗ[ℚ] hom X Z
  id_deg (X) : Deg 0 (id X)
  d_id (X) : (hom X X).d (id X) = 0
  comp_deg {X Y Z} {j i} {g : hom Y Z} {f : hom X Y} :
    Deg j g → Deg i f → Deg (j+i) (comp g f)
  d_comp {X Y Z} {j} {g : hom Y Z} (f : hom X Y) (hg : Deg j g) :
    (hom X Z).d (comp g f) =
      comp ((hom Y Z).d g) f + sign j • comp g ((hom X Y).d f)
  id_comp {X Y} (f : hom X Y) : comp (id Y) f = f
  comp_id {X Y} (f : hom X Y) : comp f (id X) = f
  assoc {W X Y Z} (h : hom Y Z) (g : hom X Y) (f : hom W X) :
    comp (comp h g) f = comp h (comp g f)

namespace DGCat

attribute [simp] id_comp comp_id d_id id_deg

variable (D : DGCat.{u})

abbrev Z (X Y : D.Obj) := (D.hom X Y).cycles 0

def zid (X : D.Obj) : D.Z X X := ⟨D.id _, D.id_deg _, D.d_id _⟩

def zcomp {X Y T : D.Obj} (g : D.Z Y T) (f : D.Z X Y) : D.Z X T :=
  ⟨D.comp g.1 f.1, D.comp_deg g.2.1 f.2.1,
    by
      have hg : _ = _ := g.2.2
      have hf : _ = _ := f.2.2
      show (D.hom _ _).d _ = 0
      rw [D.d_comp _ g.2.1, hg, hf]
      simp⟩

theorem hh₁ {X Y T : D.Obj} (g : D.Z Y T) (f f' : D.Z X Y)
    (h : (D.hom X Y).π 0 f = (D.hom X Y).π 0 f') :
    (D.hom X T).π 0 (D.zcomp g f) = (D.hom X T).π 0 (D.zcomp g f') := by
  obtain ⟨y,hy,e⟩ := show f-f' ∈ (D.hom X Y).boundaries 0 from (Submodule.Quotient.eq _).mp h
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨D.comp g.1 y, D.comp_deg g.2.1 hy, ?_⟩
  change (D.hom _ _).d _ = D.comp g.1 f.1 - D.comp g.1 f'.1
  change (D.hom _ _).d y = f.1 - f'.1 at e
  rw [D.d_comp _ g.2.1, g.2.2, e]
  simp

theorem hh₂ {X Y T : D.Obj} (g g' : D.Z Y T) (f : D.Z X Y)
    (h : (D.hom Y T).π 0 g = (D.hom Y T).π 0 g') :
    (D.hom X T).π 0 (D.zcomp g f) = (D.hom X T).π 0 (D.zcomp g' f) := by
  obtain ⟨y,hy,e⟩ := show g-g' ∈ (D.hom Y T).boundaries 0 from (Submodule.Quotient.eq _).mp h
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨D.comp y f.1, D.comp_deg hy f.2.1, ?_⟩
  change (D.hom _ _).d _ = D.comp g.1 f.1 - D.comp g'.1 f.1
  change (D.hom _ _).d y = g.1 - g'.1 at e
  rw [D.d_comp _ hy, f.2.2, e]
  simp

def hcomp {X Y T : D.Obj} (f : (D.hom X Y).H 0) (g : (D.hom Y T).H 0) : (D.hom X T).H 0 :=
  Quotient.liftOn₂ f g
    (fun x y => (D.hom _ _).π 0 (D.zcomp y x)) <| by
      intro x y x' y' hx hy
      exact (D.hh₁ y x x' (Quotient.sound hx)).trans (D.hh₂ y y' x' (Quotient.sound hy))

instance : Category.{0} D.Obj where
  Hom X Y := (D.hom X Y).H 0
  id X := (D.hom X X).π 0 (D.zid X)
  comp := D.hcomp
  id_comp {X Y} f := by
    induction f using Quotient.inductionOn with
    | _ f =>
      change (D.hom _ _).π 0 (D.zcomp f (D.zid X)) = (D.hom _ _).π 0 f
      exact congrArg _ (Subtype.ext (D.comp_id f.1))
  comp_id {X Y} f := by
    induction f using Quotient.inductionOn with
    | _ f =>
      change (D.hom _ _).π 0 (D.zcomp (D.zid Y) f) = (D.hom _ _).π 0 f
      exact congrArg _ (Subtype.ext (D.id_comp f.1))
  assoc f g h := by
    induction f,g,h using Quotient.inductionOn₃ with
    | _ f g h =>
      change (D.hom _ _).π 0 (D.zcomp h (D.zcomp g f)) =
        (D.hom _ _).π 0 (D.zcomp (D.zcomp h g) f)
      exact congrArg _ (Subtype.ext (D.assoc h.1 g.1 f.1).symm)

instance : Preadditive D.Obj where
  homGroup X Y := inferInstanceAs (AddCommGroup ((D.hom X Y).H 0))
  add_comp X Y Z f f' g := by
    induction f,f',g using Quotient.inductionOn₃ with
    | _ f f' g =>
      have e : D.zcomp g (f+f') = D.zcomp g f + D.zcomp g f' := Subtype.ext (map_add _ _ _)
      exact congrArg ((D.hom _ _).π 0) e
  comp_add X Y Z f g g' := by
    induction f,g,g' using Quotient.inductionOn₃ with
    | _ f g g' =>
      have e : D.zcomp (g+g') f = D.zcomp g f + D.zcomp g' f := by
        apply Subtype.ext
        change D.comp (g.1 + g'.1) f.1 = _
        rw [map_add]
        rfl
      exact congrArg ((D.hom _ _).π 0) e

instance (X Y : D.Obj) : Module ℚ (X ⟶ Y) := inferInstanceAs (Module ℚ ((D.hom X Y).H 0))

def π {X Y : D.Obj} : D.Z X Y →ₗ[ℚ] (X ⟶ Y) := (D.hom _ _).π 0

theorem π_surjective {X Y : D.Obj} : Function.Surjective (D.π : D.Z X Y → _) :=
  Submodule.mkQ_surjective _

@[simp] theorem π_zid (X : D.Obj) : D.π (D.zid X) = 𝟙 X := rfl

@[simp] theorem π_zcomp {X Y T : D.Obj} (g : D.Z Y T) (f : D.Z X Y) :
    D.π (D.zcomp g f) = D.π f ≫ D.π g := rfl

theorem π_eq_iff {X Y : D.Obj} {f g : D.Z X Y} :
    D.π f = D.π g ↔ ∃ t, Deg (-1) t ∧ (D.hom X Y).d t = f.1 - g.1 :=
  Submodule.Quotient.eq _

end DGCat

/-- Strict DG functor. -/
structure Strict (C : DGCat.{u}) (D : DGCat.{v}) where
  obj : C.Obj → D.Obj
  map {X Y} : Chain (C.hom X Y) (D.hom (obj X) (obj Y))
  map_id (X) : map (C.id X) = D.id _
  map_comp {X Y T} (g : C.hom Y T) (f : C.hom X Y) :
    map (C.comp g f) = D.comp (map g) (map f)

namespace Strict

variable {C : DGCat.{u}} {D : DGCat.{v}} {E : DGCat.{w}} (F : Strict C D)

def zmap {X Y : C.Obj} (f : C.Z X Y) : D.Z (F.obj X) (F.obj Y) :=
  ⟨F.map f.1, F.map.deg f.2.1, by
    show (D.hom _ _).d _ = 0
    rw [F.map.d, f.2.2]
    exact map_zero _
    ⟩

/-- Map on homotopy classes. Naming this map lets Lean compare two applications
without unfolding the quotient lift and its proof of well-definedness. -/
@[reducible] def hMap {X Y : C.Obj} : (X ⟶ Y) → (F.obj X ⟶ F.obj Y) :=
  Quotient.lift (fun x => D.π (F.zmap x)) <| by
    intro x y h
    obtain ⟨t,ht,e⟩ := C.π_eq_iff.mp (Quotient.sound h)
    apply D.π_eq_iff.mpr
    exact ⟨F.map t, F.map.deg ht, by rw [F.map.d, e]; exact map_sub F.map.val _ _⟩

@[instance_reducible]
def h : C.Obj ⥤ D.Obj where
  obj := F.obj
  map := F.hMap
  map_id X := congrArg D.π (show F.zmap (C.zid X) = D.zid _ from Subtype.ext (F.map_id _))
  map_comp f g := by
    induction f,g using Quotient.inductionOn₂ with
    | _ f g =>
      have e : F.zmap (C.zcomp g f) = D.zcomp (F.zmap g) (F.zmap f) :=
        Subtype.ext (F.map_comp _ _)
      exact congrArg D.π e

@[simp] theorem h_map_π {X Y} (f : C.Z X Y) :
    F.h.map (C.π f) = D.π (F.zmap f) := rfl

@[instance_reducible]
def id (C : DGCat) : Strict C C where
  obj X := X
  map := .id _
  map_id _ := rfl
  map_comp _ _ := rfl

@[instance_reducible]
def comp (G : Strict D E) (F : Strict C D) : Strict C E where
  obj X := G.obj (F.obj X)
  map := G.map.comp F.map
  map_id _ := (congrArg G.map (F.map_id _)).trans (G.map_id _)
  map_comp _ _ := (congrArg G.map (F.map_comp _ _)).trans (G.map_comp _ _)

end Strict

namespace DGCat

/-- A strict cone Z of f : X → Y. Its underlying graded object is the sum of Y (coordinates
i,p) and X[1] (coordinates j,q); off-diagonal differential. Fixed by d j = i f. -/
structure Cone (C : DGCat) {X Y : C.Obj} (f : C.Z X Y) where
  obj : C.Obj
  i : C.Z Y obj
  p : C.hom obj Y
  j : C.hom X obj
  q : C.hom obj X
  p_deg : Deg 0 p
  j_deg : Deg (-1) j
  q_deg : Deg 1 q
  d_j : (C.hom _ _).d j = C.comp i.1 f.1
  pi : C.comp p i.1 = C.id _
  qj : C.comp q j = C.id _
  pj : C.comp p j = 0
  qi : C.comp q i.1 = 0
  total : C.comp i.1 p + C.comp j q = C.id _

/-- Shift by n via closed graded isomorphism. -/
structure Shift (C : DGCat) (X : C.Obj) (n : ℤ) where
  obj : C.Obj
  to_ : C.hom X obj
  from_ : C.hom obj X
  to_deg : Deg (-n) to_
  from_deg : Deg n from_
  d_to : (C.hom _ _).d to_ = 0
  left_inv : C.comp from_ to_ = C.id X
  right_inv : C.comp to_ from_ = C.id obj

end DGCat

/-- Strong pretriangulation. -/
class Stable (C : DGCat) : Prop where
  zero : ∃ X : C.Obj, C.id X = 0
  cone {X Y} (f : C.Z X Y) : Nonempty (C.Cone f)
  shift (X : C.Obj) (n : ℤ) : Nonempty (C.Shift X n)

namespace DGCat

open Limits

variable (C : DGCat) [Stable C]

instance : HasZeroObject C.Obj := by
  obtain ⟨X,h⟩ := Stable.zero (C := C)
  exact (show IsZero X from (IsZero.iff_id_eq_zero X).mpr (by
    have : C.zid X = 0 := Subtype.ext h
    rw [←π_zid, this, map_zero])).hasZeroObject

def cone {X Y} (f : C.Z X Y) : C.Cone f := Classical.choice (Stable.cone f)
def shift (X) (n) : C.Shift X n := Classical.choice (Stable.shift X n)

variable (C : DGCat)

/-- Distinguished (right exact pair). -/
def Tri {X Y T : C.Obj} (f : X ⟶ Y) (g : Y ⟶ T) : Prop :=
  ∃ (f' : C.Z X Y) (c : C.Cone f') (e : c.obj ≅ T),
    C.π f' = f ∧ C.π c.i ≫ e.hom = g

theorem Cone.tri {C : DGCat} {X Y} {f : C.Z X Y} (c : C.Cone f) :
    C.Tri (C.π f) (C.π c.i) :=
  ⟨_, c, .refl _, rfl, Category.comp_id _⟩

end DGCat
end OAI.NumberTheory.Langlands.DG
