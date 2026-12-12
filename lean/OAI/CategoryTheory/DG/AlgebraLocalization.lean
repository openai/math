import OAI.CategoryTheory.BigradedDG.Morita.PointedCategories
import OAI.CategoryTheory.DG.AlgebraDenominators
import OAI.CategoryTheory.DG.DGLocalization.DetectingFamilies
import OAI.CategoryTheory.DG.DerivedBimodule.MarkedClass

/-!
We relate derived maps of algebras to maps of one-object DG categories and track the marked
homogeneous classes.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Limits
set_option backward.isDefEq.respectTransparency false

namespace DGLocalization

def pointHomotopicalRetract : HomotopicalRetract Morita.DGAlgebra.pointed where
  back := Morita.DGAlgebra.endAlg
  forward _ _ _ h := (Morita.DGAlgebra.pointed_we h).morita
  backward _ _ _ h := Morita.DGAlgebra.endAlg_we h.1
  unitIso := Iso.refl _

variable [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat]
  [LeftProper DG.DGCat] [HasDGLocalization]

theorem dgCatDetectsDiagramLocalizationsUnder (X : DG.DGCat) :
    DetectsDiagramLocalizations (fun _ : Unit => (homotopical_under X).hoAction) :=
  (DetectingFamily.dgCat.under X).detectsDiagramLocalizations _ (by
    intros
    rw [Homotopical.hoAction_apply, Homotopical.map_ho]; rfl)

theorem algDetectsDiagramLocalizations :
    DetectsDiagramLocalizations (fun _ : Unit => homotopical_asDgCat.hoAction) := by
  have e : homotopical_asDgCat.hoAction =
      pointHomotopicalRetract.forward.hoAction.trans (homotopical_under _).hoAction :=
    HoAction.ext (by
      intros
      rw [HoAction.trans_apply, Homotopical.hoAction_apply, Homotopical.map_ho,
          Homotopical.hoAction_apply,
        Homotopical.hoAction_apply, Homotopical.map_ho, Homotopical.map_ho]
      rfl)
  rw [e]
  exact pointHomotopicalRetract.detectsDiagramLocalizations
    (dgCatDetectsDiagramLocalizationsUnder _)

end DGLocalization

end

end OAI.CategoryTheory.DG

/-! Strictification (up to isomorphism on target side) for derived maps. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

open Limits

namespace DGLocalization

variable [HasCofFactorization DG.DGCat] [LeftProper DG.DGCat]

theorem HomotopicalRetract.strict {C D : Type*} [Category C] [Relative C]
    [Category D] [Relative D] [HasFiniteColimits D]
    {F : C ⥤ D} (R : HomotopicalRetract F) {I : Type*} {G : I → D ⥤ DG.DGCat}
    (L : DetectingFamily G) {X Y : C} (d : DerivedHom X Y) :
    ∃ (W : C) (e : DerivedHom Y W) (f : X ⟶ W),
      IsIso e ∧ d ≫ e = ho f := by
  obtain ⟨W, f, k, _, hk, hk'⟩ := L.strict_cof (R.forward.map d)
  refine ⟨_, ho (R.unitComponent Y).hom ≫ R.backward.map (inv k),
    (R.unitComponent X).hom ≫ R.back.map f, ?_, ?_⟩
  · change IsIso (_ ≫ R.backward.lift.map _)
    have := (WeakEq.iso (R.unitComponent Y).hom).isIso
    have : IsIso (R.backward.lift.map (inv k)) := by infer_instance
    exact IsIso.comp_isIso
  · rw [← assoc, R.natural, assoc, ← R.backward.map_comp, ← hk', assoc,
      IsIso.hom_inv_id, comp_id, Homotopical.map_ho, ho_comp]

end DGLocalization

open DGLocalization

variable [HasCofFactorization DG.DGCat] [LeftProper DG.DGCat] [CofCategory DG.DGCat]
  [HasColimitsOfSize.{0, 0} DG.DGCat]
    {A B : Morita.DGAlgebra}

theorem alg_strictify (d : DerivedHom A B) :
    ∃ (C : Morita.DGAlgebra) (e : DerivedHom B C) (f : A ⟶ C),
      IsIso e ∧ d ≫ e = ho f :=
  pointHomotopicalRetract.strict (DetectingFamily.dgCat.under _) d

end

end OAI.CategoryTheory.DG

/-! Algebra localization and universal property. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Limits
set_option backward.isDefEq.respectTransparency false

variable {A B C : Morita.DGAlgebra} {S : AlgebraDenominators A} {d : DerivedHom A B}

theorem localizesAlg_ho (f : A ⟶ B) :
    LocalizesAlg S (ho f) ↔ Localizes S (ho (Morita.DGAlgebra.asCategory.map f)) := by
  rw [LocalizesAlg, hoAlgebraInclusion_ho]

variable [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat]
  [LeftProper DG.DGCat] [HasDGLocalization]

theorem hoAlgebraInclusion_detects (iso : IsIso (hoAlgebraInclusion d)) : IsIso d :=
  DGLocalization.algDetectsDiagramLocalizations.detectD d (fun _ => iso)

theorem invertsAlg_ho (f : A ⟶ B) :
    InvertsAlg S (ho f) ↔ InvertsClasses S (Morita.DGAlgebra.asCategory.map f) := by
  rw [InvertsAlg, hoAlgebraInclusion_ho, invertsDerived_ho]

theorem InvertsAlg.post (h : InvertsAlg S d) (e : DerivedHom B C) :
    InvertsAlg S (d ≫ e) := by
  rw [InvertsAlg, HoAction.comp]
  exact InvertsDerived.post h _

namespace LocalizesAlg

theorem post (h : LocalizesAlg S d) (e : DerivedHom B C) [IsIso e] :
    LocalizesAlg S (d ≫ e) := by
  rw [LocalizesAlg, HoAction.comp]
  exact Localizes.post h _

theorem lifts (h : LocalizesAlg S d)
    {e : DerivedHom A C} (he : InvertsAlg S e) : ∃! g, d ≫ g = e :=
  DGLocalization.algDetectsDiagramLocalizations.descent (fun _ => ⟨S, h, he⟩)

theorem epi (h : LocalizesAlg S d) : Epi d :=
  HasLocDescent.epi DGLocalization.algDetectsDiagramLocalizations.descent (fun _ => ⟨S, h⟩)

theorem isIso_of_fac (h : LocalizesAlg S d) {e : DerivedHom A C}
    (k : LocalizesAlg S e) {g : DerivedHom B C} (hg : d ≫ g = e) : IsIso g :=
  hoAlgebraInclusion_detects (Localizes.isIso_of_fac h k
    ((hoAlgebraInclusion.comp ..).symm.trans (congrArg (fun t => hoAlgebraInclusion t) hg)))

end LocalizesAlg

theorem AlgebraDenominators.exists_localizes (S : AlgebraDenominators A) :
    ∃ (B : Morita.DGAlgebra) (f : A ⟶ B), LocalizesAlg S (ho f) :=
  ⟨S.localizedCat, S.localizationMap, (localizesAlg_ho _).mpr
      S.localizingCell_localizationMap.localizes⟩

/-- Intrinsic universal property (for inversion, use cohomology). -/
theorem localizesAlg_iff :
    LocalizesAlg S d ↔ InvertsAlg S d ∧
      ∀ {C : Morita.DGAlgebra} {e : DerivedHom A C}, InvertsAlg S e → ∃! g, d ≫ g = e := by
  refine ⟨fun h => ⟨h.inverts, h.lifts⟩, ?_⟩
  rintro ⟨hd, l⟩
  obtain ⟨Q, f, h⟩ := S.exists_localizes
  obtain ⟨g, hg⟩ := (h.lifts hd).exists
  obtain ⟨k, hk⟩ := (l h.inverts).exists
  have : IsIso g :=
    ⟨k, (h.lifts h.inverts).unique (by rw [← assoc, hg, hk]) (comp_id _),
       (l hd).unique (by rw [← assoc,hk,hg]) (comp_id _)⟩
  exact hg ▸ h.post g

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

open Limits Function

variable {A B C : Morita.DGAlgebra}

/-- Underlying denominator classes as ring elements. -/
abbrev HomogeneousClass.ringElement (s : HomogeneousClass A.toCategory) :
    Morita.AlgebraCohomology A :=
  Morita.toEnd s.cls

/-- Denominators having underlying element in the given set. -/
def algDenoms (S : Set (Morita.AlgebraCohomology A)) : AlgebraDenominators A :=
  {s | s.ringElement ∈ S}

/-- Homogeneous elements. -/
def HomogeneousSet (S : Set (Morita.AlgebraCohomology A)) : Prop :=
  ∀ s ∈ S, ∃ d, Morita.Homogeneous d s.val

theorem HomogeneousSet.range {S : Set (Morita.AlgebraCohomology A)} (h : HomogeneousSet S) :
    HomogeneousClass.ringElement '' algDenoms S = S := by
  ext s
  constructor
  · rintro ⟨_, t, rfl⟩; exact t
  · intro hs
    obtain ⟨d, g⟩ := h s hs
    exact ⟨⟨(), (), d, s.val, g⟩, hs, rfl⟩

theorem HomogeneousSet.image {S : Set (Morita.AlgebraCohomology A)} (h : HomogeneousSet S)
    (f : Morita.AlgebraMorphismClass A B) :
    HomogeneousSet (f.algebraMap '' S) := by
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨d, g⟩ := h s hs
  exact ⟨d, f.onCohomology.map_degree g⟩

theorem HomogeneousSet.subset {S T : Set (Morita.AlgebraCohomology A)} (h : HomogeneousSet S)
    (le : T ⊆ S) :
    HomogeneousSet T := fun _ ht => h _ (le ht)

theorem denom_invertible_iff (s : HomogeneousClass A.toCategory) :
    s.Invertible ↔ IsUnit s.ringElement :=
  Morita.invertible_iff_isUnit (show A.cohomHom () () from s.cls)

theorem denom_ringElement_map (s : HomogeneousClass A.toCategory) (f : A ⟶ B) :
    (s.map (Morita.DGAlgebra.asCategory.map f)).ringElement =
      (Morita.AlgebraMorphismClass.ofFunctor f).algebraMap s.ringElement :=
  (Morita.toQuasiFunctor_cohomology f _ _ _).symm

theorem invertsClasses_asDGC (S : AlgebraDenominators A) (f : A ⟶ B) :
    InvertsClasses S (Morita.DGAlgebra.asCategory.map f) ↔
      ∀ s ∈ S, IsUnit ((Morita.AlgebraMorphismClass.ofFunctor f).algebraMap s.ringElement) := by
  simp only [InvertsClasses, denom_invertible_iff, denom_ringElement_map]

theorem algebraClass_isUnit_iff {f : Morita.AlgebraMorphismClass A B} (i : f.IsIso)
    (s : Morita.AlgebraCohomology A) :
    IsUnit (f.algebraMap s) ↔ IsUnit s :=
  isUnit_map_iff (AlgEquiv.ofBijective f.algebraMap i.algebraMap_bijective) s

variable [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat]
  [LeftProper DG.DGCat] [HasDGLocalization]

theorem invertsAlg_cancel_right (S : AlgebraDenominators A) (d : DerivedHom A B)
    (e : DerivedHom B C) [IsIso e] :
    InvertsAlg S (d ≫ e) ↔ InvertsAlg S d :=
  ⟨fun h => by simpa using h.post (inv e), fun h => h.post _⟩

theorem localizesAlg_cancel_right (S : AlgebraDenominators A) (d : DerivedHom A B)
    (e : DerivedHom B C) [IsIso e] :
    LocalizesAlg S (d ≫ e) ↔ LocalizesAlg S d :=
  ⟨fun h => by simpa using h.post (inv e), fun h => h.post _⟩

theorem invertsAlg_iff (S : AlgebraDenominators A) (d : DerivedHom A B) :
    InvertsAlg S d ↔
      ∀ s ∈ S, IsUnit ((DerivedBimodule.quasiFunctorClass d).algebraMap s.ringElement) := by
  obtain ⟨Y, e, f, he, h⟩ := alg_strictify d
  rw [← invertsAlg_cancel_right S d e, h, invertsAlg_ho, invertsClasses_asDGC,
    ← DerivedBimodule.quasiFunctorClass_ho, ← h, DerivedBimodule.quasiFunctorClass_comp]
  simp only [Morita.AlgebraMorphismClass.comp_algebraMap, algebraClass_isUnit_iff
      (DerivedBimodule.quasiFunctorClass_iso e)]

theorem invertsAlg_algDenoms {S : Set (Morita.AlgebraCohomology A)} (g : HomogeneousSet S)
    (d : DerivedHom A B) :
    InvertsAlg (algDenoms S) d ↔ ∀ s ∈ S, IsUnit ((DerivedBimodule.quasiFunctorClass d).algebraMap
        s) := by
  rw [invertsAlg_iff]
  conv_rhs =>
    rw [← g.range]
    simp only [Set.forall_mem_image]
  rfl

end

end OAI.CategoryTheory.DG

/-! Maps of marked dg algebras. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Limits
set_option backward.isDefEq.respectTransparency false

variable {A B C : Morita.DGAlgebra}

def MapsAlg (S : AlgebraDenominators A) (T : AlgebraDenominators B) (d : DerivedHom A B) : Prop :=
  MapsMarks S T (hoAlgebraInclusion d)

namespace MapsAlg
variable {S : AlgebraDenominators A} {T : AlgebraDenominators B} {U : AlgebraDenominators C}
  {d : DerivedHom A B}

theorem id (S : AlgebraDenominators A) : MapsAlg S S (𝟙 (Ho.of A)) := by
  rw [MapsAlg, HoAction.id]; exact MapsMarks.id _

theorem ho_iff (f : A ⟶ B) :
    MapsAlg S T (ho f) ↔ MapsMarks S T (ho (Morita.DGAlgebra.asCategory.map f)) := by
  rw [MapsAlg, hoAlgebraInclusion_ho]

theorem post (hd : MapsAlg S T d) {e : DerivedHom B C} (he : InvertsAlg T e) :
    InvertsAlg S (d ≫ e) := by
  rw [InvertsAlg, HoAction.comp]; exact hd he

variable [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat]
  [LeftProper DG.DGCat] [HasDGLocalization]

theorem test {e : DerivedHom B C} (h : LocalizesAlg T e) :
    MapsAlg S T d ↔ InvertsAlg S (d ≫ e) := by
  rw [MapsAlg, InvertsAlg, HoAction.comp]
  exact MapsMarks.test h

end MapsAlg

end

end OAI.CategoryTheory.DG
