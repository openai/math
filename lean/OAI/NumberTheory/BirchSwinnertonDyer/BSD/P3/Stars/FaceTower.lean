module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Sections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cochain
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.HomologyLimit.Homology
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Face cohomology via cofinal systems of tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

variable {I J : Type} [Preorder I] [SmallCategory J]
  {d : I ⥤ Finset ι}

structure Sweep (p : Aster ι G → Prop) (J : Type) [SmallCategory J]
    (d : I ⥤ Finset ι) where
  stars : J ⥤ I ⥤ Subtype p
  face : ∀ j i, ((stars.obj j).obj i).val.face = d.obj i

namespace Sweep

variable (s : Sweep p J d) {X : Subtype p ⥤ C} (F : FaceLimit X)

def diag (X : Subtype p ⥤ C) : J ⥤ I ⥤ C :=
  s.stars ⋙ (Functor.whiskeringRight ..).obj X

def cone : Cone (s.diag X) where
  pt := d ⋙ F.diagram
  π :=
    { app := fun j =>
      { app := fun i => F.proj _ (s.face j i).ge
        naturality := fun i k f =>
          (F.map_proj (leOfHom (d.map f)) _ (s.face j k).ge).trans
            (F.proj_map ((s.stars.obj j).map f) (s.face j i).ge).symm }
      naturality := by
        intro j k f; erw [Functor.const_obj_map, Category.id_comp]; ext i
        exact (F.proj_map ((s.stars.map f).app i) (s.face j i).ge).symm }

def Full : Prop :=
  ∀ i (A : Subtype p), A.val.face = d.obj i → ∃ j, (s.stars.obj j).obj i ≤ A


lemma limit [HasZeroMorphisms C] [IsCofilteredOrEmpty J] (h : s.Full) :
    Nonempty (IsLimit (s.cone F)) := by
  refine ⟨evaluationJointlyReflectsLimits _ fun i => ?_⟩
  let u : J ⥤ {A : Subtype p // A.val.face = d.obj i} :=
    { obj j := ⟨_,s.face j i⟩
      map f := homOfLE (leOfHom ((s.stars.map f).app i))
      map_id _ := Subsingleton.elim ..
      map_comp _ _ := Subsingleton.elim .. }
  have : u.Initial := by
    apply Functor.initial_of_exists_of_isCofiltered
    · intro A; obtain ⟨j,hj⟩ := h i A.val A.property; exact ⟨j,⟨homOfLE hj⟩⟩
    · intro _ _ _ _; exact ⟨_,𝟙 _, Subsingleton.elim ..⟩
  exact (Functor.Initial.isLimitWhiskerEquiv u _).symm
    (F.complete.here (d.obj i)).isLimit

open SharedCat HomologicalComplex

variable [Abelian C] (c : Cell I) [c.HasCochain C]

def coCone : Cone (s.diag X ⋙ c.cochainFunctor) :=
  c.cochainFunctor.mapCone (s.cone F)

def hCone (n : ℤ) : Cone ((s.diag X ⋙ c.cochainFunctor) ⋙ homologyFunctor C _ n) :=
  (homologyFunctor ..).mapCone (s.coCone F c)

variable [HasLimitsOfShape J C] [IsCofilteredOrEmpty J]

lemma limitCo (h : s.Full) : Nonempty (IsLimit (s.coCone F c)) :=
  ⟨isLimitOfPreserves _ (s.limit F h).some⟩


variable [HasExactLimitsOfShape J C]

lemma limitH (h : s.Full) (n) : Nonempty (IsLimit (s.hCone F c n)) := by
  have : PreservesLimitsOfShape J (homologyFunctor C (.up ℤ) n) :=
    HomologyLimit.preserves_of_exact _
  exact ⟨isLimitOfPreserves _ (s.limitCo F c h).some⟩

lemma exactAt (h : s.Full) (n)
    (he : ∀ j, (c.cochain (s.stars.obj j ⋙ X)).ExactAt n) :
    (c.cochain (d ⋙ F.diagram)).ExactAt n := by
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  exact (s.limitH F c h n).some.hom_ext fun j =>
    ((exactAt_iff_isZero_homology _ _).mp (he j)).eq_of_tgt _ _

end Sweep

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
