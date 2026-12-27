module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CubeLimit
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import Mathlib.Algebra.Homology.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Grid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Exact


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice

open _root_.CategoryTheory CategoryTheory Limits SharedCat P3.Stars

variable {ι : Type} {p : Aster ι Unit → Prop}
  {C : Type*} [Category* C] [Abelian C]

/-- The category of sectorwise systems with a specified face completion.
Maps are natural transformations on tests (needn't commute with sectors). -/
public structure Completed (p : Aster ι Unit → Prop)
    (C : Type*) [Category* C] [Abelian C] where
  slice : Slice p C
  laws : slice.Laws
  completion : Completion laws

namespace Completed

public abbrev system (x : Completed p C) : Test p ⥤ C := x.laws.system

public instance : Category (Completed p C) :=
  inferInstanceAs (Category (InducedCategory _ (system (p := p) (C := C))))

public instance : Preadditive (Completed p C) :=
  inferInstanceAs (Preadditive (InducedCategory _ (system (p := p) (C := C))))

public abbrev systems : Completed p C ⥤ Test p ⥤ C := inducedFunctor system

public instance : (systems (p := p) (C := C)).Additive where
  map_add := by intros; rfl

public abbrev diagrams : Completed p C ⥤ Finset ι ⥤ C where
  obj x := x.completion.diagram
  map f := FaceLimit.map _ _ f.hom
  map_id x := x.completion.map_id
  map_comp f g := FaceLimit.map_comp _ _ _ f.hom g.hom

public instance : (diagrams (p := p) (C := C)).Additive where
  map_add {_ _ f g} := FaceLimit.map_add _ _ f.hom g.hom

public abbrev test (b : Test p) : Completed p C ⥤ C :=
  systems ⋙ (evaluation _ _).obj b

public abbrev face (I : Finset ι) : Completed p C ⥤ C :=
  diagrams ⋙ (evaluation _ _).obj I

variable {B : Base ι Unit}

section

variable (a : Test p)

abbrev fixed : Completed p C ⥤ Fixed a ⥤ C :=
  systems ⋙ (Functor.whiskeringLeft ..).obj (Fixed.incl a)

def cone (x : Completed p C) : Cone ((fixed a).obj x) where
  pt := (face a.face).obj x
  π :=
    { app := fun b => x.completion.eval b.test b.face.ge
      naturality := fun b _ f =>
        (Category.id_comp _).trans (x.completion.eval_arr b.face.ge (Fixed.shrink f.le).le).symm }

def isLimit (dp : Domain B p) (x : Completed p C) : IsLimit (cone a x) where
  lift s := x.completion.fixedLift dp a.mem (fun b hb rb => s.π.app ⟨b,hb,rb⟩) (by
    intro b c h hb rb hc rc
    exact s.w (homOfLE (show (⟨b,hb,rb⟩ : Fixed a) ≤ ⟨c,hc,rc⟩ from h)))
  fac s b := x.completion.fixedLift_eval dp a.mem _ _ b.test b.face b.center
  uniq s _ h := x.completion.fixed_ext dp a.mem (fun b hb rb =>
    (h ⟨b,hb,rb⟩).trans (by rw [x.completion.fixedLift_eval _ _ _ _ b hb rb]))

set_option backward.isDefEq.respectTransparency false in
def iso [HasLimitsOfSize.{0,0} C] (dp : Domain B p) :
    fixed (C := C) a ⋙ lim ≅ face a.face := by
  let s (x : Completed p C) : LimitCone ((fixed a).obj x) := ⟨_,isLimit a dp x⟩
  refine NatIso.ofComponents (fun x => limit.isoLimitCone (s x)) ?_
  intro x y f
  apply (s y).isLimit.hom_ext
  intro b
  have m : (face a.face).map f ≫ (s y).cone.π.app b =
      (s x).cone.π.app b ≫ ((fixed a).map f).app b :=
    x.completion.map_app_proj y.completion f.hom _ b.test b.face.ge
  rw [Category.assoc, limit.isoLimitCone_hom_π, Category.assoc, m,
    ← Category.assoc, limit.isoLimitCone_hom_π]
  exact limMap_π ((fixed a).map f) b

end

variable [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]
  (dp : Domain B p)
  {K L : CochainComplex (Completed p C) ℤ}

include dp

lemma testQi (I) (f : K ⟶ L)
    (q : ∀ b, Test.face b = I → TestQi f (test b)) :
    TestQi f (face I) := by
  by_cases e : ∃ a : Test p, a.face = I
  · obtain ⟨a,rfl⟩ := e
    exact (Fixed.testQi dp (fixed a) (fun x => ⟨_,x.laws,rfl⟩)
      (fun b => q _ b.face)).iso (iso a dp)
  · exact TestQi.zero fun x => x.completion.isZero _ (fun _ h => e ⟨_,h⟩)

/-- Completion preserves testwise quasi-isomorphisms. -/
public lemma quasiIso_face (f : K ⟶ L) (I)
    (q : ∀ b, Test.face b = I →
      QuasiIso (((test b).mapHomologicalComplex _).map f)) :
    QuasiIso (((face I).mapHomologicalComplex _).map f) :=
  testQi dp I f q

public lemma acyclic_face (K : CochainComplex (Completed p C) ℤ) (I)
    (q : ∀ b, Test.face b = I →
      (((test b).mapHomologicalComplex _).obj K).Acyclic) :
    (((face I).mapHomologicalComplex _).obj K).Acyclic :=
  (testQi_zero_iff ..).mp (testQi dp I 0 fun b h => (testQi_zero_iff ..).mpr (q b h))

public lemma isSES_diagrams {X Y Z : Completed p C}
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : ∀ b, IsSES ((test b).map f) ((test b).map g)) :
    IsSES (diagrams.map f) (diagrams.map g) := by
  have z : f ≫ g = 0 :=
    InducedCategory.Hom.ext (NatTrans.ext (funext fun b => (h b).zero))
  obtain ⟨K,e⟩ := exists_test_ses C (ShortComplex.mk f g z)
  exact .of_app fun I => (e (face I)).mp (testQi dp I 0 fun b _ => (e (test b)).mpr (h b))


variable [LinearOrder ι]

/-- As at recurrence level (`OpenPort.Wake`), index by all finite
faces, in degree the cardinality, zero object at the empty face. -/
public abbrev formal : Completed p C ⥤ CochainComplex C ℤ :=
  diagrams ⋙ (cube ι).cochainFunctor

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
attribute [local instance] AB4Star.of_AB5Star

public lemma isSES_formal {X Y Z : Completed p C}
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : ∀ b, IsSES ((test b).map f) ((test b).map g)) :
    IsSES (formal.map f) (formal.map g) :=
  have := (cube ι).cochain_preserves_finite_colimits (C := C)
  (isSES_diagrams dp h).map (cube ι).cochainFunctor

open HomologicalComplex

public abbrev total : CochainComplex (Completed p C) ℤ ⥤ CochainComplex C ℤ :=
  diagrams.mapHomologicalComplex _ ⋙ complexOfFunctorsToFunctorToComplex ⋙ (cube ι).totalFunctor

public lemma quasiIso_total (f : K ⟶ L)
    (q : ∀ b, QuasiIso (((test b).mapHomologicalComplex _).map f)) :
    QuasiIso (total.map f) :=
  Cube.quasiIso
    (complexOfFunctorsToFunctorToComplex.map ((diagrams.mapHomologicalComplex _).map f))
    fun I => quasiIso_face dp f I (fun b _ => q b)

public lemma acyclic_total (K : CochainComplex (Completed p C) ℤ)
    (q : ∀ b, (((test b).mapHomologicalComplex _).obj K).Acyclic) :
    (total.obj K).Acyclic := by
  have z := quasiIso_total dp (0 : K ⟶ K) fun b => by
    rw [Functor.map_zero, quasiIso_zero_iff]; exact q b
  have : complexOfFunctorsToFunctorToComplex (T := Finset ι) (V := C)
      (c := .up ℤ) |>.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  apply (quasiIso_zero_iff _).mp
  rwa [Functor.map_zero] at z

end Completed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice
