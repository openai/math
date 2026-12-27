module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.DayBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Change

/-!
# Day, frozen at a represented argument
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Category Functor Limits
open BSD.P2

namespace BSD.SharedCat.BiAdd

universe h
variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]
  (μ : BiAdd P Q R)

/-- With represented first argument `p` the Day product
is change along `μ(p,−)`. -/
def dayLeftReps (p : P) :
    μ.day.left ((reps P).obj p) ≅ Obj.change (μ.left p) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun g ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    ext T : 3
    exact μ.day_map_id_left _ g T)

/-- With represented second argument `q` the Day product
is change along `μ(−,q)`. -/
def dayRightReps (q : Q) :
    μ.day.right ((reps Q).obj q) ≅ Obj.change (μ.right q) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    ext T : 3
    exact μ.day_map_id_right f _ T)


@[reassoc]
lemma dayLeftReps_natural {p p' : P} (f : p ⟶ p') (G : Obj Q) :
    μ.day.map ((reps P).map f) (𝟙 G) ≫ (μ.dayLeftReps p').hom.app G =
      (μ.dayLeftReps p).hom.app G ≫
        (Obj.changeNat (μ.toFunctor.map f)).app G := by
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  ext T : 3
  exact μ.day_map_id_right ((reps P).map f) G T

@[reassoc]
lemma dayRightReps_natural (F : Obj P) {q q' : Q} (g : q ⟶ q') :
    μ.day.map (𝟙 F) ((reps Q).map g) ≫ (μ.dayRightReps q').hom.app F =
      (μ.dayRightReps q).hom.app F ≫
        (Obj.changeNat (μ.flip.toFunctor.map g)).app F := by
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  ext T : 3
  exact μ.day_map_id_left F ((reps Q).map g) T

@[reassoc]
lemma dayLeftReps_reps (p : P) (q : Q) :
    (μ.dayLeftReps p).hom.app ((reps Q).obj q) ≫ (Obj.changeReps (μ.left p)).hom.app q =
      (μ.dayReps.app p q).hom :=
  Category.comp_id _

@[reassoc]
lemma dayRightReps_reps (p : P) (q : Q) :
    (μ.dayRightReps q).hom.app ((reps P).obj p) ≫ (Obj.changeReps (μ.right q)).hom.app p =
      (μ.dayReps.app p q).hom :=
  Category.comp_id _

end BSD.SharedCat.BiAdd

end OAI.NumberTheory.BirchSwinnertonDyer
