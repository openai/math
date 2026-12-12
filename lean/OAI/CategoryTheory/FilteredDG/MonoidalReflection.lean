import OAI.CategoryTheory.FilteredDG.TensorProduct

/-!
Change of bounds is lax monoidal. Compatibility of the two sets of bounds makes the tensor
comparison invertible.
-/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y Z : Cochain}

variable {c d : GradingBounds}
open FilteredCat

namespace ChangeBounds

structure MonoidalChange (E : TruncationFamily c d) where
  quotientMaps (A B : FilteredCat c) :
    QuotientMaps ((E.truncation A).homQuotient.convolution (E.truncation B).homQuotient)

abbrev MonoidalChange.plain (E : TruncationFamily c d) : MonoidalChange E :=
  ⟨fun _ _ => .plain _⟩

namespace MonoidalChange
variable {E : TruncationFamily c d} (T : MonoidalChange E) (A B : FilteredCat c)

abbrev targetQuotient :
    HomQuotient d ((fixedObjects A).convolution (fixedObjects B))
      (fixedObjects (E.obj A ⊗ E.obj B)) :=
  (T.quotientMaps A B).homQuotient.trans (((ChangeBounds.tensorTruncation d).pair (E.obj A)
        (E.obj B)).homQuotient)

abbrev rawComparison (E : TruncationFamily c d) (A B : FilteredCat c) :
    FixedObjects.Hom ((fixedObjects A).convolution (fixedObjects B))
      (fixedObjects (E.obj (A ⊗ B))) :=
  ((ChangeBounds.tensorTruncation c).pair A B).homQuotient.map ≫
    (E.truncation (A ⊗ B)).homQuotient.map

abbrev mul :
    E.obj A ⊗ E.obj B ⟶ E.obj (A ⊗ B) :=
  (T.targetQuotient A B).descend (Z := fixedObjects (E.obj (A ⊗ B))) (E.obj (A ⊗ B)).fits
    (rawComparison E A B)

lemma targetQuotient_map :
    (T.targetQuotient A B).map.underlying =
      (E.μ A ⊗ₘ E.μ B) ≫ tensorComparison (E.obj A) (E.obj B) := by
  change (T.quotientMaps A B).homQuotient.map.underlying ≫ tensorComparison (E.obj A) (E.obj B) = _
  rw [QuotientMaps.map]
  rfl

lemma via :
    ((E.μ A ⊗ₘ E.μ B) ≫ tensorComparison (E.obj A) (E.obj B)) ≫ (T.mul A B).underlying =
      tensorComparison A B ≫ E.μ (A ⊗ B) := by
  refine Eq.trans (congrArg (· ≫ (T.mul A B).underlying) (T.targetQuotient_map A B).symm) ?_
  exact (T.targetQuotient A B).map_descend (Z := fixedObjects (E.obj (A ⊗ B)))
    (E.obj (A ⊗ B)).fits (rawComparison E A B)

abbrev unit (E : TruncationFamily c d) :
    𝟙_ (FilteredCat d) ⟶ E.obj (𝟙_ (FilteredCat c)) :=
  (E.truncation (𝟙_ (FilteredCat c))).homQuotient.map

abbrev totalReflectionMap (E : TruncationFamily c d) :
    FilteredCat.total c ⟶ E.cast ⋙ FilteredCat.total d where
  app := E.μ
  naturality _ _ f := (E.natural f).symm

def triangle : (tensorLift d).Triangle (FilteredCat.total c) E.cast where
  η := totalReflectionMap E
  cover := E.full
  unit := unit E
  mul := T.mul
  e_unit := rfl
  e_mul := T.via

@[implicit_reducible] def lax : E.cast.LaxBraided :=
  T.triangle.lax

abbrev comparisonInverse {I : Type} {L : FixedObjects I} (s t : Truncation d L) :
    InverseData (s.send t L.id) :=
  ⟨t.send s L.id,
    s.send_inv t L.id L.id (Category.id_comp _),
    t.send_inv s L.id L.id (Category.id_comp _)⟩

abbrev unitInverseData (E : TruncationFamily c d) :
    InverseData (unit E) :=
  comparisonInverse (.refl FixedObjects.tensorUnit (FixedObjects.tensorUnit_fits d))
    (E.truncation (𝟙_ (FilteredCat c)))

variable [c.TensorCompatible d]

abbrev targetTruncation :
    Truncation d ((fixedObjects A).convolution (fixedObjects B)) :=
  ⟨fixedObjects (E.obj A ⊗ E.obj B), (E.obj A ⊗ E.obj B).fits, T.targetQuotient A B⟩

abbrev sourceTruncation (E : TruncationFamily c d) (A B : FilteredCat c) :
    Truncation d ((fixedObjects A).convolution (fixedObjects B)) :=
  ⟨fixedObjects (E.obj (A ⊗ B)), (E.obj (A ⊗ B)).fits,
    (changeTensorBoundsHomQuotient A B d).trans (E.truncation (A ⊗ B)).homQuotient⟩

def mulInverseData : InverseData (T.mul A B) :=
  comparisonInverse (T.targetTruncation A B) (sourceTruncation E A B)

@[implicit_reducible] def strong : E.cast.Braided :=
  letI := T.lax
  toBraided E.cast (unitInverseData E) (fun X Y => T.mulInverseData X Y)

end MonoidalChange

end ChangeBounds

end

end OAI.CategoryTheory.FilteredDG

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y Z : Cochain}

variable {c d : GradingBounds}
namespace ChangeBounds.MonoidalChange

abbrev loosen (h : c.Tighter d) : MonoidalChange (TruncationFamily.loosen h) where
  quotientMaps _ _ :=
    ⟨fun _ _ => 𝟙 _, fun _ _ => 𝟙 _,
      fun _ _ => (id_tensorHom_id _ _).symm,
      fun _ _ => (id_tensorHom_id _ _).symm⟩

abbrev cut (h : c.weights ⊆ d.weights) : MonoidalChange (TruncationFamily.cut h) where
  quotientMaps _ _ :=
    ⟨fun _ _ => 𝟙 _, fun _ _ => 𝟙 _,
      fun _ _ => (id_tensorHom_id _ _).symm,
      fun _ _ => (id_tensorHom_id _ _).symm⟩

abbrev incl (c : GradingBounds) := loosen (GradingBounds.Tighter.full c)

abbrev reflect (c d : GradingBounds) := plain (TruncationFamily.reflect c d)

end ChangeBounds.MonoidalChange

open ChangeBounds Functor.LaxMonoidal

namespace FilteredCat

instance : (incl c).LaxBraided := (MonoidalChange.incl c).lax

instance [c.TensorCompatible GradingBounds.full] : (incl c).Braided :=
  (MonoidalChange.incl c).strong

instance : (reflect c d).LaxBraided := (MonoidalChange.reflect c d).lax

instance [c.TensorCompatible d] : (reflect c d).Braided := (MonoidalChange.reflect c d).strong

instance (h : c.weights ⊆ d.weights) : (cut c d h).LaxBraided :=
  (MonoidalChange.cut h).lax

instance (h : c.weights ⊆ d.weights) [c.TensorCompatible d] : (cut c d h).Braided :=
  (MonoidalChange.cut h).strong

end FilteredCat

namespace FilteredCat

abbrev reflectionMap (c d : GradingBounds) :
    incl c ⟶ reflect c d ⋙ incl d :=
  (TruncationFamily.reflect c d).reflectionMap

lemma reflect_μ (A B : FilteredCat c) (d : GradingBounds) :
    (((reflectionMap c d).app A).underlying ⊗ₘ ((reflectionMap c d).app B).underlying) ≫
        tensorComparison ((reflect c d).obj A) ((reflect c d).obj B) ≫
          (μ (reflect c d) A B).underlying =
      tensorComparison A B ≫ ((reflectionMap c d).app (A ⊗ B)).underlying :=
  (MonoidalChange.reflect c d).via A B

/-- After cut, total tensor comparison agrees. -/
lemma cut_μ (A B : FilteredCat c) (h : c.weights ⊆ d.weights) :
    tensorComparison ((cut c d h).obj A) ((cut c d h).obj B) ≫
        (μ (cut c d h) A B).underlying =
      tensorComparison A B :=
  ((MonoidalChange.cut h).targetQuotient A B).map_descend
    (Z := fixedObjects ((cut c d h).obj (A ⊗ B))) ((cut c d h).obj (A ⊗ B)).fits
    (MonoidalChange.rawComparison (TruncationFamily.cut h) A B)

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y Z : Cochain}

namespace FilteredCat
open ChangeBounds Functor.LaxMonoidal

variable {c d : GradingBounds}

instance (priority := low) (h : c.Tighter d) : (loosen h).LaxBraided :=
  (MonoidalChange.loosen h).lax

instance (priority := low) [c.TensorCompatible d] (h : c.Tighter d) :
    (loosen h).Braided :=
  (MonoidalChange.loosen h).strong

lemma loosen_μ (h : c.Tighter d) (A B : FilteredCat c) :
    tensorComparison ((loosen h).obj A) ((loosen h).obj B) ≫
      (μ (loosen h) A B).underlying = tensorComparison A B :=
  ((MonoidalChange.loosen h).targetQuotient A B).map_descend
    (Z := fixedObjects ((loosen h).obj (A ⊗ B))) ((loosen h).obj (A ⊗ B)).fits
    (MonoidalChange.rawComparison (TruncationFamily.loosen h) A B)

universe v' u'
variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C]

/-- Tensor comparison tested on total. -/
def underlyingTensorMap (F : C ⥤ FilteredCat c) [F.LaxMonoidal] (X Y : C) :
    (F.obj X).underlying ⊗ (F.obj Y).underlying ⟶ (F.obj (X ⊗ Y)).underlying :=
  tensorComparison (F.obj X) (F.obj Y) ≫ (μ F X Y).underlying

lemma isMonoidal_of_underlyingTensorMap
    {F G : C ⥤ FilteredCat c} [F.LaxMonoidal] [G.LaxMonoidal]
    (θ : F ⟶ G)
    (unit : (θ.app _).underlying.obj ((ε F).underlying.obj ()) = (ε G).underlying.obj ())
    (mul : ∀ X Y, ((θ.app X).underlying ⊗ₘ (θ.app Y).underlying) ≫ underlyingTensorMap G X Y =
      underlyingTensorMap F X Y ≫ (θ.app (X ⊗ Y)).underlying) :
    NatTrans.IsMonoidal θ := by
  constructor
  · exact hom_ext (DGCat.unit_ext unit)
  · intro X Y
    have := tensorComparison_epi (F.obj X) (F.obj Y)
    apply hom_ext
    apply (cancel_epi (tensorComparison (F.obj X) (F.obj Y))).mp
    calc
      _ = _ := (mul X Y).symm
      _ = _ := by
        rw [underlyingTensorMap, ← Category.assoc, tensorComparison_natural]
        rfl

lemma underlyingTensorMap_comp (F : C ⥤ FilteredCat c) (G : FilteredCat c ⥤ FilteredCat d)
    [F.LaxMonoidal] [G.LaxMonoidal] (X Y : C) :
    underlyingTensorMap (F ⋙ G) X Y =
      underlyingTensorMap G (F.obj X) (F.obj Y) ≫ (G.map (μ F X Y)).underlying :=
  rfl

lemma underlyingTensorMap_loosen (h : c.Tighter d) (A B : FilteredCat c) :
    underlyingTensorMap (loosen h) A B = tensorComparison A B := loosen_μ ..

lemma underlyingTensorMap_comp_loosen (F : C ⥤ FilteredCat c) [F.LaxMonoidal]
    (h : c.Tighter d) (X Y : C) :
    underlyingTensorMap (F ⋙ loosen h) X Y = underlyingTensorMap F X Y := by
  rw [underlyingTensorMap_comp, underlyingTensorMap_loosen]
  rfl

lemma underlyingTensorMap_id (A B : FilteredCat c) :
    underlyingTensorMap (𝟭 (FilteredCat c)) A B = tensorComparison A B := rfl

end FilteredCat

open FilteredCat Functor.LaxMonoidal
namespace ChangeBounds.MonoidalChange

variable {c d : GradingBounds} {E : TruncationFamily c d}

lemma underlyingTensorMap_cast (T : MonoidalChange E) (A B : FilteredCat c) :
    letI := T.lax
    (E.μ A ⊗ₘ E.μ B) ≫ underlyingTensorMap E.cast A B = tensorComparison A B ≫ E.μ (A ⊗ B) :=
  T.via A B

lemma unit_isMonoidal (T : MonoidalChange E) (h : d.Tighter c) :
    letI := T.lax
    NatTrans.IsMonoidal (E.adj h).unit := by
  let := T.lax
  apply isMonoidal_of_underlyingTensorMap _ rfl
  intro A B
  rw [underlyingTensorMap_id, underlyingTensorMap_comp_loosen]
  exact T.underlyingTensorMap_cast A B

lemma underlyingTensorMap_loosen_cast (T : MonoidalChange E) (h : d.Tighter c)
    (A B : FilteredCat d) :
    letI := T.lax
    (E.μ ((FilteredCat.loosen h).obj A) ⊗ₘ E.μ ((FilteredCat.loosen h).obj B)) ≫
        underlyingTensorMap (FilteredCat.loosen h ⋙ E.cast) A B =
      tensorComparison A B ≫ E.μ ((FilteredCat.loosen h).obj (A ⊗ B)) := by
  let := T.lax
  dsimp only
  rw [underlyingTensorMap_comp, ← Category.assoc, T.underlyingTensorMap_cast]
  change (tensorComparison _ _ ≫ _) ≫ (E.map _).underlying = _
  rw [Category.assoc, E.natural, ← Category.assoc, loosen_μ]

lemma counit_isMonoidal (T : MonoidalChange E) (h : d.Tighter c) :
    letI := T.lax
    NatTrans.IsMonoidal (E.adj h).counit := by
  let := T.lax
  apply isMonoidal_of_underlyingTensorMap _ rfl
  intro A B
  have :=
    ((E.full ((FilteredCat.loosen h).obj A)).tensor (E.full ((FilteredCat.loosen h).obj B))).epi
  apply (cancel_epi (E.μ ((FilteredCat.loosen h).obj A) ⊗ₘ E.μ ((FilteredCat.loosen h).obj B))).mp
  change _ ≫ ((E.counitApp h A).underlying ⊗ₘ (E.counitApp h B).underlying) ≫ _ =
    _ ≫ _ ≫ (E.counitApp h (A ⊗ B)).underlying
  rw [← Category.assoc, tensorHom_comp_tensorHom, E.counitApp_comp_eq_id, E.counitApp_comp_eq_id,
    id_tensorHom_id, underlyingTensorMap_id, Category.id_comp, ← Category.assoc,
    T.underlyingTensorMap_loosen_cast, Category.assoc, E.counitApp_comp_eq_id]
  rfl

end ChangeBounds.MonoidalChange

namespace FilteredCat

variable {c d : GradingBounds}

lemma reflectAdj_unit_isMonoidal (h : d.Tighter c) :
    NatTrans.IsMonoidal (reflectAdj h).unit :=
  (ChangeBounds.MonoidalChange.reflect c d).unit_isMonoidal h

lemma reflectAdj_counit_isMonoidal (h : d.Tighter c) :
    NatTrans.IsMonoidal (reflectAdj h).counit :=
  (ChangeBounds.MonoidalChange.reflect c d).counit_isMonoidal h

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG
