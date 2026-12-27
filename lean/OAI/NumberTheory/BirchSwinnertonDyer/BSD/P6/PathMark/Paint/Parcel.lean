module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.CubeSplit
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Biproduct calculus for GL

The operations on `Parcel` let us swap and regroup direct summands when
comparing the maps they induce on vertical homology.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Paint

open CategoryTheory.Limits
open Preadditive

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
variable {X Y Z T W : C}

namespace Pairing

variable {i : X ⟶ Y} {p : Y ⟶ Z} {r : Y ⟶ X} {s : Z ⟶ Y}

theorem bisect (h : Pairing i p r s) : Bisect i p := ⟨_,_,h⟩

theorem swap (h : Pairing i p r s) : Pairing s r p i :=
  ⟨h.sp, h.ir, h.sr, h.ip, (add_comm ..).trans h.total⟩

theorem ext (h : Pairing i p r s) {f g : T ⟶ Y}
    (h₁ : f ≫ r = g ≫ r) (h₂ : f ≫ p = g ≫ p) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← h.total]
  simp only [comp_add, ← Category.assoc, h₁,h₂]

theorem coext (h : Pairing i p r s) {f g : Y ⟶ T}
    (h₁ : i ≫ f = i ≫ g) (h₂ : s ≫ f = s ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← h.total]
  simp [h₁,h₂]


def fill (_h : Pairing i p r s) (a : T ⟶ X) (b : T ⟶ Z) : T ⟶ Y :=
  a ≫ i + b ≫ s

@[reassoc] theorem fill_r (h : Pairing i p r s) (a : T ⟶ X) (b : T ⟶ Z) :
    h.fill a b ≫ r = a := by simp [fill,h.ir,h.sr]

@[reassoc] theorem fill_p (h : Pairing i p r s) (a : T ⟶ X) (b : T ⟶ Z) :
    h.fill a b ≫ p = b := by simp [fill,h.ip,h.sp]

variable {Y' : C} {i' : X ⟶ Y'} {p' : Y' ⟶ Z} {r' : Y' ⟶ X} {s' : Z ⟶ Y'}

def bridge (h : Pairing i p r s) (h' : Pairing i' p' r' s') : Y ≅ Y' where
  hom := h'.fill r p
  inv := h.fill r' p'
  hom_inv_id := by apply h.ext <;> simp [fill_r, fill_p]
  inv_hom_id := by apply h'.ext <;> simp [fill_r, fill_p]

theorem map (h : Pairing i p r s) (F : C ⥤ D) [F.Additive] :
    Pairing (F.map i) (F.map p) (F.map r) (F.map s) := by
  constructor <;> simp only [← F.map_comp, ← F.map_add, h.ir,h.sp,h.ip,h.sr,h.total,
    F.map_id,F.map_zero]

theorem trivial_right (X) (h : IsZero Z) :
    Pairing (𝟙 X) (0 : X ⟶ Z) (𝟙 X) 0 :=
  ⟨by simp, h.eq_of_src _ _, by simp, by simp, by simp⟩

theorem trivial_left (Z) (h : IsZero X) :
    Pairing (0 : X ⟶ Z) (𝟙 Z) 0 (𝟙 Z) := (trivial_right Z h).swap

end Pairing

structure Twins (X Z Y : C) where
  i : X ⟶ Y
  p : Y ⟶ Z
  r : Y ⟶ X
  s : Z ⟶ Y
  pair : Pairing i p r s

theorem Twins.rotate {U V : C} (a : Twins X Y U) (b : Twins Y Z V)
    (h : Twins U Z T) (k : Twins X V W) : bud T = bud W := by
  let f := k.pair.fill (h.r ≫ a.r) (b.pair.fill (h.r ≫ a.p) h.p)
  let g := h.pair.fill (a.pair.fill k.r (k.p ≫ b.r)) (k.p ≫ b.p)
  refine bud_iso ⟨f,g,h.pair.ext (a.pair.ext ?_ ?_) ?_,k.pair.ext ?_ (b.pair.ext ?_ ?_)⟩
  all_goals simp [f,g,Pairing.fill_r, Pairing.fill_p, Pairing.fill_r_assoc, Pairing.fill_p_assoc]

/-- Biproduct choices convenient as class for Stem monoid. -/
class Ship (C : Type*) [Category* C] [Preadditive C] where
  parcel : Parcel C

abbrev parcel (C : Type*) [Category* C] [Preadditive C] [Ship C] : Parcel C := Ship.parcel

variable [Ship C]

instance : Zero (Stem C) := ⟨bud (parcel C).nil⟩

instance : Add (Stem C) where
  add := Quotient.lift₂ (fun X Y => bud ((parcel C).join.obj (X,Y))) (by
    rintro _ _ _ _ ⟨i⟩ ⟨j⟩
    exact bud_iso ((parcel C).join.mapIso (Iso.prod i j)))

theorem bud_zero (h : IsZero X) : bud X = 0 :=
  bud_iso (h.iso (parcel C).zero)

theorem Pairing.add {i : X ⟶ Y} {p : Y ⟶ Z} {r s}
    (h : Pairing i p r s) : bud Y = bud X + bud Z :=
  bud_iso (h.bridge ((parcel C).pair (X,Z)))

def twins (X Y : C) : Twins X Y ((parcel C).join.obj (X,Y)) :=
  ⟨_, _, _, _, (parcel C).pair (X,Y)⟩

instance : AddCommMonoid (Stem C) where
  add_assoc := by
    intro x y z; induction x using Stem.ind; induction y using Stem.ind; induction z using Stem.ind
    exact Twins.rotate (twins ..) (twins ..) (twins ..) (twins ..)
  zero_add := fun x => Stem.ind x (fun X => (Pairing.trivial_left X (parcel C).zero).add.symm)
  add_zero := fun x => Stem.ind x (fun X => (Pairing.trivial_right X (parcel C).zero).add.symm)
  nsmul := nsmulRec
  add_comm := fun x y => by
    induction x using Stem.ind; induction y using Stem.ind
    rename_i X Y
    exact ((parcel C).pair (X,Y)).swap.add

def plant [Ship D] (F : C ⥤ D) [F.Additive] : Stem C →+ Stem D where
  toFun := Stem.map F
  map_zero' := bud_zero (F.map_isZero (parcel C).zero)
  map_add' := by
    intro x y; induction x using Stem.ind; induction y using Stem.ind
    rename_i X Y
    exact (((parcel C).pair (X,Y)).map F).add

@[simp] theorem plant_bud [Ship D] (F : C ⥤ D) [F.Additive] (X) :
    plant F (bud X) = bud (F.obj X) := rfl

variable {I J : Type*} [Category* I] [Category* J]

omit [Ship C] in
theorem pair_apps {F G H : I ⥤ C} {i : F ⟶ G} {p : G ⟶ H}
    {r : G ⟶ F} {s : H ⟶ G}
    (h : ∀ x, Pairing (i.app x) (p.app x) (r.app x) (s.app x)) :
    Pairing i p r s := by
  constructor <;> refine NatTrans.ext (funext fun x => ?_)
  exacts [(h _).ir, (h _).sp, (h _).ip, (h _).sr, (h _).total]

open CategoryTheory.Functor

def combine {A B : Type*} [Category* A] [Category* B] :
    (I ⥤ A) × (I ⥤ B) ⥤ (I ⥤ A × B) where
  obj x := x.1.prod' x.2
  map f := f.1.prod' f.2
  map_id _ := rfl
  map_comp _ _ := rfl


instance : Ship (I ⥤ C) := ⟨{
  nil := (Functor.const I).obj (parcel C).nil
  zero := (IsZero.iff_id_eq_zero _).mpr
    (NatTrans.ext (funext fun _ => (parcel C).zero.eq_of_src _ _))
  join := combine ⋙ (whiskeringRight ..).obj (parcel C).join
  inj := whiskerLeft combine ((whiskeringRight I _ _).map (parcel C).inj)
  sec := whiskerLeft combine ((whiskeringRight I _ _).map (parcel C).sec)
  ret := whiskerLeft combine ((whiskeringRight I _ _).map (parcel C).ret)
  prj := whiskerLeft combine ((whiskeringRight I _ _).map (parcel C).prj)
  pair x := pair_apps (fun y => (parcel C).pair (x.1.obj y, x.2.obj y))
}⟩

def mate (F G : I ⥤ C) : I ⥤ C :=
  F.prod' G ⋙ (parcel C).join

@[simp] theorem bud_mate (F G : I ⥤ C) : bud (mate F G) = bud F + bud G := rfl

def prePlant (A : J ⥤ I) : Stem (I ⥤ C) →+ Stem (J ⥤ C) :=
  plant ((whiskeringLeft ..).obj A)

def postPlant [Ship D] (F : C ⥤ D) [F.Additive] : Stem (I ⥤ C) →+ Stem (I ⥤ D) :=
  plant ((whiskeringRight ..).obj F)

def patchPlant (I : Type*) [Category* I] : Stem C →+ Stem (I ⥤ C) :=
  haveI : (Functor.const I (C := C)).Additive := ⟨by intros; rfl⟩
  plant (Functor.const I)

@[simp] theorem pre_bud (A : J ⥤ I) (F : I ⥤ C) :
    prePlant A (bud F) = bud (A ⋙ F) := rfl
@[simp] theorem post_bud [Ship D] (F : C ⥤ D) [F.Additive] (G : I ⥤ C) :
    postPlant F (bud G) = bud (G ⋙ F) := rfl
@[simp] theorem patch_bud (X : C) :
    patchPlant I (bud X) = bud ((Functor.const I).obj X) := rfl

omit [Ship C] [Preadditive C] [Preadditive D] in
theorem const_post (X : C) (F : C ⥤ D) :
    (Functor.const I).obj X ⋙ F = (Functor.const I).obj (F.obj X) :=
  Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq (F.map_id X))

section join

omit [Ship C]

variable (P : Parcel C) {x y z : C × C}

open CategoryTheory.Prod

theorem Parcel.join_add (f g : x ⟶ y) :
    P.join.map ((f.1+g.1) ×ₘ (f.2+g.2)) = P.join.map f + P.join.map g := by
  apply (P.pair y).ext <;> simp

theorem Parcel.join_zero : P.join.map (0 ×ₘ 0 : x ⟶ y) = 0 := by
  apply (P.pair y).ext <;> simp

theorem Parcel.pair_join {i : x ⟶ y} {p : y ⟶ z} {r : y ⟶ x} {s : z ⟶ y}
    (h : Pairing i.1 p.1 r.1 s.1) (g : Pairing i.2 p.2 r.2 s.2) :
    Pairing (P.join.map i) (P.join.map p) (P.join.map r) (P.join.map s) := by
  constructor
  · rw [← P.join.map_comp, ← P.join.map_id, show i ≫ r = 𝟙 _ from Prod.ext h.ir g.ir]
  · rw [← P.join.map_comp, ← P.join.map_id, show s ≫ p = 𝟙 _ from Prod.ext h.sp g.sp]
  · rw [← P.join.map_comp, show i ≫ p = 0 ×ₘ 0 from Prod.ext h.ip g.ip, P.join_zero]
  · rw [← P.join.map_comp, show s ≫ r = 0 ×ₘ 0 from Prod.ext h.sr g.sr, P.join_zero]
  · rw [← P.join.map_comp, ← P.join.map_comp, ← P.join_add, ← P.join.map_id]
    congr 1
    exact Prod.ext h.total g.total

theorem Parcel.bisect_join {i : x ⟶ y} {p : y ⟶ z}
    (h : Bisect i.1 p.1) (g : Bisect i.2 p.2) :
    Bisect (P.join.map i) (P.join.map p) := by
  obtain ⟨r,s,h⟩ := h
  obtain ⟨r',s',g⟩ := g
  exact (P.pair_join (r := r ×ₘ r') (s := s ×ₘ s') h g).bisect

end join

end BSD.P6.PathMark.Paint

end
end OAI.NumberTheory.BirchSwinnertonDyer
