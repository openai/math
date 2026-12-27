module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.Coherence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj.Vector

/-! # Pointed comparisons for functors and bifunctors -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4
open P2 SharedCat

section

variable {P Q R C D E : Type*}
    [Category* P] [Category* Q] [Category* R] [Category* C] [Category* D] [Category* E]
    [Preadditive P] [Preadditive Q] [Preadditive R]
    [Preadditive C] [Preadditive D] [Preadditive E]
    [HasVectors P] [HasVectors Q] [HasVectors R]
    [HasVectors C] [HasVectors D] [HasVectors E]

/-- A square commuting and preserving vector conventions.
```
      u
   P --> Q
 F |     | G
   C --> D
      v
```
-/
structure VecSquare (u : P ⥤ Q) (v : C ⥤ D) (F : P ⥤ C) (G : Q ⥤ D)
    [Vec.Push u] [Vec.Push v] [Vec.Push F] [Vec.Push G] where
  iso : u ⋙ G ≅ F ⋙ v
  unit : (Vec.push G (Vec.push u Vec.one)).ap (iso.hom.app _) =
    Vec.push v (Vec.push F Vec.one)

/-- A square with horizontal bifunctors. -/
structure VecPanel (u : BiAdd P Q R) (v : BiAdd C D E)
    (F : P ⥤ C) (G : Q ⥤ D) (H : R ⥤ E)
    [Vec.Prod u] [Vec.Prod v] [Vec.Push F] [Vec.Push G] [Vec.Push H] where
  cmp : u.Compare v F G H
  unit : (Vec.prod v (Vec.push F Vec.one) (Vec.push G Vec.one)).ap (cmp.app _ _).hom =
    Vec.push H (Vec.prod u Vec.one Vec.one)

variable {F : P ⥤ C} {G : Q ⥤ D} {H : R ⥤ E} [Vec.Push F] [Vec.Push G] [Vec.Push H]
variable {X : P} {Y : Q}

omit [Preadditive P] [Preadditive Q] [Preadditive C] [Preadditive D] in
set_option backward.isDefEq.respectTransparency false in
lemma VecSquare.comm {u : P ⥤ Q} {v : C ⥤ D} [Vec.Push u] [Vec.Push v]
    (s : VecSquare u v F G) (x : Vec X) :
    (Vec.push G (Vec.push u x)).ap (s.iso.hom.app X) = Vec.push v (Vec.push F x) := by
  rw [show x = Vec.one.ap x.hom by simp [Vec.ap_one]]
  rw [← Vec.push_ap, ← Vec.push_ap, ← Vec.ap_comp, ← Functor.comp_map, s.iso.hom.naturality,
    Vec.ap_comp, s.unit, Functor.comp_map, Vec.push_ap, Vec.push_ap]

set_option backward.isDefEq.respectTransparency false in
lemma VecPanel.comm {u : BiAdd P Q R} {v : BiAdd C D E} [Vec.Prod u] [Vec.Prod v]
    (s : VecPanel u v F G H) (x : Vec X) (y : Vec Y) :
    (Vec.prod v (Vec.push F x) (Vec.push G y)).ap (s.cmp.app X Y).hom =
      Vec.push H (Vec.prod u x y) := by
  rw [show x = Vec.one.ap x.hom by simp [Vec.ap_one],
      show y = Vec.one.ap y.hom by simp [Vec.ap_one]]
  rw [← Vec.push_ap, ← Vec.push_ap, ← Vec.prod_ap, ← Vec.ap_comp, s.cmp.naturality,
    Vec.ap_comp, s.unit, Vec.push_ap, Vec.prod_ap]

end

universe h

variable {P Q R C D E : Type*}
    [Category.{h} P] [Category.{h} Q] [Category.{h} R]
    [Category.{h} C] [Category.{h} D] [Category.{h} E]
    [Preadditive P] [Preadditive Q] [Preadditive R]
    [Preadditive C] [Preadditive D] [Preadditive E]
    [HasVectors P] [HasVectors Q] [HasVectors R]
    [HasVectors C] [HasVectors D] [HasVectors E]
variable {F : P ⥤ C} {G : Q ⥤ D} {H : R ⥤ E} [Vec.Push F] [Vec.Push G] [Vec.Push H]
    [F.Additive] [G.Additive] [H.Additive]

private lemma rep_one :
    Vec.push (reps P) Vec.one = Vec.one :=
  Vec.ext ((reps P).map_id _)

/-- Change of coefficients along a pointed square. -/
def VecSquare.change {u : P ⥤ Q} {v : C ⥤ D} [Vec.Push u] [Vec.Push v]
    [u.Additive] [v.Additive] (s : VecSquare u v F G) :
    VecSquare (Obj.change u) (Obj.change v) (Obj.change F) (Obj.change G) where
  iso := Obj.changeIso s.iso
  unit := by
    erw [← rep_one (P := P), Obj.vec_change_reps u, Obj.vec_change_reps G,
      Obj.vec_change_reps F, Obj.vec_change_reps v, ← s.unit, ← Vec.push_ap]
    rfl

lemma VecSquare.change_app_reps {u : P ⥤ Q} {v : C ⥤ D} [Vec.Push u] [Vec.Push v]
    [u.Additive] [v.Additive] (s : VecSquare u v F G) (X : P) :
    s.change.iso.hom.app ((reps _).obj X) = (reps _).map (s.iso.hom.app X) :=
  rfl

/-- Day product respects pointing of comparisons. -/
def VecPanel.day {u : BiAdd P Q R} {v : BiAdd C D E} [Vec.Prod u] [Vec.Prod v]
    (s : VecPanel u v F G H) :
    VecPanel u.day v.day (Obj.change F) (Obj.change G) (Obj.change H) where
  cmp := s.cmp.day
  unit := by
    erw [← rep_one (P := P), ← rep_one (P := Q), Obj.vec_change_reps F, Obj.vec_change_reps G,
      Obj.vec_day_reps v, Obj.vec_day_reps u, Obj.vec_change_reps H, ← s.unit, ← Vec.push_ap]
    rfl

lemma VecPanel.day_app_reps {u : BiAdd P Q R} {v : BiAdd C D E} [Vec.Prod u] [Vec.Prod v]
    (s : VecPanel u v F G H) (X : P) (Y : Q) :
    (s.day.cmp.app ((reps _).obj X) ((reps _).obj Y)).hom =
      (reps _).map (s.cmp.app X Y).hom :=
  rfl

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
