import OAI.CategoryTheory.DG.DerivedBimodule.AlgebraModule
import OAI.CategoryTheory.FilteredDG.IndexedDG
import OAI.CategoryTheory.FilteredDG.SplitTruncation

/-!
Taking Hom complexes between marked objects gives weight components and column modules over the
weight-zero category.
-/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG DG

structure IndexedFiltered (c : GradingBounds) (I : Type) where
  filteredCat : FilteredCat c
  markedObj : I → filteredCat.Obj

abbrev PointedCat (c : GradingBounds) := IndexedFiltered c Unit

namespace IndexedFiltered

variable {c : GradingBounds} {I J : Type}

structure Map (X Y : IndexedFiltered c I) where
  underlying : X.filteredCat ⟶ Y.filteredCat
  preservesMarks (i : I) : underlying.underlying.obj (X.markedObj i) = Y.markedObj i

variable {X Y Z : IndexedFiltered c I}

private theorem Map.ext {f g : Map X Y} (h : f.underlying = g.underlying) : f = g := by
  cases f; cases g; cases h; rfl

instance : Category (IndexedFiltered c I) where
  Hom := Map
  id X := ⟨𝟙 X.filteredCat, fun _ => rfl⟩
  comp f g := ⟨f.underlying ≫ g.underlying, fun i =>
    (congrArg g.underlying.underlying.obj (f.preservesMarks i)).trans (g.preservesMarks i)⟩
  id_comp f := Map.ext (Category.id_comp f.underlying)
  comp_id f := Map.ext (Category.comp_id f.underlying)
  assoc f g h := Map.ext (Category.assoc f.underlying g.underlying h.underlying)

theorem ext {f g : X ⟶ Y} (h : f.underlying = g.underlying) : f = g := Map.ext h

def forget : IndexedFiltered c I ⥤ FilteredCat c where
  obj := filteredCat
  map f := f.underlying
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (forget (c := c) (I := I)).Faithful := ⟨ext⟩

def total : IndexedFiltered c I ⥤ IndexedDG I where
  obj X := ⟨X.filteredCat.underlying, X.markedObj⟩
  map f := ⟨f.underlying.underlying, f.preservesMarks⟩
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev fiber (i j : I) : IndexedFiltered c I ⥤ Cochain :=
  total ⋙ IndexedDG.fiber i j

abbrev filtration (X : IndexedFiltered c I) (i j : I) : WeightFiltration ((fiber i j).obj X) :=
  X.filteredCat.filtration (X.markedObj i) (X.markedObj j)

lemma filteredMap (f : X ⟶ Y) (i j : I) :
    PreservesFiltration (X.filtration i j) (Y.filtration i j) ((fiber i j).map f) :=
  FilteredCat.filteredMap_on f.underlying (f.preservesMarks i) (f.preservesMarks j)

def markedSubcat : IndexedFiltered c I ⥤ FilteredCat c where
  obj X :=
    { underlying := (total.obj X).dg.toCategory
      filtration := X.filtration
      weightOperator_comp := fun {i j k} => X.filteredCat.weightOperator_comp (a := X.markedObj i) (b := X.markedObj j) (d := X.markedObj k)
      weightOperator_unit := fun _ => X.filteredCat.weightOperator_unit _
      comp_mem := fun {i j k m n x y} =>
        X.filteredCat.comp_mem (m := m) (n := n) (x := x) (y := y)
          (a := X.markedObj i) (b := X.markedObj j) (d := X.markedObj k)
      unit_mem := fun _ => X.filteredCat.unit_mem _
      fits := fun _ _ => X.filteredCat.fits _ _ }
  map f := ⟨IndexedDG.atMarkedSubcat (total.map f), filteredMap f⟩
  map_id _ := rfl
  map_comp f g := FilteredCat.hom_ext ((total ⋙ IndexedDG.markedSubcat).map_comp f g)

instance : Relative (IndexedFiltered c I) := Relative.via markedSubcat

theorem homotopical_markedSubcat : Homotopical (markedSubcat (c := c) (I := I)) :=
  fun _ _ _ h => h

theorem weakEq {f : X ⟶ Y} :
    WeakEq f ↔ ∀ i j n, WeakEq ((filteredMap f i j).stage n) := by
  change WeakEq (markedSubcat.map f) ↔ _
  rw [FilteredCat.weakEq_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, fun i => ⟨i, Morita.BundledCategory.Isomorphic.refl _ _⟩⟩⟩

private lemma castHom {A B : FilteredCat c} (f : A ⟶ B) {a b : A.Obj} {x y : B.Obj}
    (ha : f.underlying.obj a = x) (hb : f.underlying.obj b = y) (n : ℕ) :
    WeakEq ((FilteredCat.filteredMap_on f ha hb).stage n) ↔
      WeakEq ((f.filteredMap a b).stage n) := by
  cases ha; cases hb
  rfl

lemma weakEq_markedSubcat {f : X ⟶ Y} : WeakEq f ↔ ∀ i j n,
    WeakEq ((f.underlying.filteredMap (X.markedObj i) (X.markedObj j)).stage n) :=
  weakEq.trans (forall_congr' fun i => forall_congr' fun j => forall_congr'
    (castHom f.underlying (f.preservesMarks i) (f.preservesMarks j)))

lemma weakEq_of_QuasiFullyFaithful {f : X ⟶ Y} (h : FilteredCat.StagewiseQuasi f.underlying) :
    WeakEq f :=
  weakEq_markedSubcat.mpr (fun _ _ => h _ _)

lemma weakEq_of {f : X ⟶ Y} (h : WeakEq f.underlying) : WeakEq f :=
  weakEq_of_QuasiFullyFaithful (FilteredCat.weakEq_iff _ |>.mp h).1

/-- Reindex stops. -/
def reindex (s : J → I) : IndexedFiltered c I ⥤ IndexedFiltered c J where
  obj X := ⟨X.filteredCat, X.markedObj ∘ s⟩
  map f := ⟨f.underlying, fun j => f.preservesMarks (s j)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Cut to stops (retaining stops). -/
def restrictObjects : IndexedFiltered c I ⥤ IndexedFiltered c I where
  obj X := ⟨markedSubcat.obj X, id⟩
  map f := ⟨markedSubcat.map f, fun _ => rfl⟩
  map_id _ := rfl
  map_comp f g := ext (markedSubcat.map_comp f g)

def markedIncl (X : IndexedFiltered c I) : restrictObjects.obj X ⟶ X :=
  ⟨⟨(Morita.IndexedCategory.ofCategory X.filteredCat.underlying).inclusionFunctor X.markedObj,
    fun i j => PreservesFiltration.id (X.filtration i j)⟩, fun _ => rfl⟩

def markedInclNat : restrictObjects (c := c) (I := I) ⟶ 𝟭 _ where
  app := markedIncl
  naturality X Y f := by
    symm
    apply ext
    apply FilteredCat.hom_ext
    apply DGCat.hom_ext (fun i => f.preservesMarks i)
    intro i j
    exact (DGCat.on_comp (markedIncl X).underlying.underlying f.underlying.underlying rfl rfl
        (f.preservesMarks i) (f.preservesMarks j)).symm

theorem weakEq_markedIncl (X : IndexedFiltered c I) : WeakEq (markedIncl X) :=
  show WeakEq (markedSubcat.map (markedIncl X)) from WeakEq.id (markedSubcat.obj X)

end IndexedFiltered

namespace IndexedDG

private lemma castHom {A B : DG.DGCat} (f : A ⟶ B) {a b : A.Obj} {x y : B.Obj}
    (ha : f.obj a = x) (hb : f.obj b = y) :
    WeakEq (DGCat.on f ha hb) ↔ (f.map a b).QuasiIso := by
  cases ha; cases hb; rfl

lemma weakEq_markedSubcat {I : Type} {X Y : IndexedDG I} {f : X ⟶ Y} :
    WeakEq f ↔ ∀ i j, (f.underlying.map (X.markedObj i) (X.markedObj j)).QuasiIso :=
  weakEq.trans (forall_congr' fun i => forall_congr' fun j =>
    castHom f.underlying (f.preservesMarks i) (f.preservesMarks j))

end IndexedDG

end

end OAI.CategoryTheory.FilteredDG

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG DG

namespace IndexedFiltered

variable {c d : GradingBounds} {I : Type} {X Y : IndexedFiltered c I}

lemma homotopical_total : Homotopical (total (c := c) (I := I)) :=
  fun _ _ f h => IndexedDG.weakEq.mpr (fun i j => (filteredMap f i j).weakEq_total
      (weakEq.mp h i j))

lemma weakEq_trivialFiltration (hx : FilteredCat.HasTrivialFiltration X.filteredCat)
    (hy : FilteredCat.HasTrivialFiltration Y.filteredCat) (f : X ⟶ Y) :
    WeakEq f ↔ WeakEq (total.map f) :=
  ⟨fun h => homotopical_total h, fun h => weakEq.mpr fun i j n =>
    ((filteredMap f i j).weakEq_top (n := n) (hx _ _ n) (hy _ _ n)).mpr (IndexedDG.weakEq.mp h i j)⟩

def subcategoryFunctor (D : HomSubcategory c) : IndexedFiltered c I ⥤ IndexedDG I where
  obj X := ⟨D.subcategoryFunctor.obj X.filteredCat, X.markedObj⟩
  map f := ⟨D.subcategoryFunctor.map f.underlying, f.preservesMarks⟩
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev subcategoryIncl (D : HomSubcategory c) : subcategoryFunctor (I := I) D ⟶ total where
  app X := ⟨D.incl.app X.filteredCat, fun _ => rfl⟩
  naturality _ _ _ := rfl

abbrev stageZero : IndexedFiltered c I ⥤ IndexedDG I :=
  subcategoryFunctor (HomSubcategory.stageZero c)

abbrev weightZero : IndexedFiltered c I ⥤ IndexedDG I :=
  subcategoryFunctor (HomSubcategory.weightZero c)

abbrev zeroPiece : IndexedFiltered c I ⥤ IndexedDG I :=
  subcategoryFunctor (HomSubcategory.zeroPiece c)

lemma homotopical_weightZero : Homotopical (weightZero (c := c) (I := I)) :=
  fun _ _ f h => IndexedDG.weakEq_markedSubcat.mpr fun i j =>
    (f.underlying.filteredMap _ _).weakEq_weight (IndexedDG.weakEq_markedSubcat.mp
        (homotopical_total h) i j) 0

lemma homotopical_zeroPiece : Homotopical (zeroPiece (c := c) (I := I)) :=
  fun _ _ f h => IndexedDG.weakEq_markedSubcat.mpr fun i j =>
    (f.underlying.filteredMap _ _).weakEq_piece (weakEq_markedSubcat.mp h i j 0) 0

def cut (c d : GradingBounds) (h : c.weights ⊆ d.weights) :
    IndexedFiltered c I ⥤ IndexedFiltered d I where
  obj X := ⟨(FilteredCat.cut _ _ h).obj X.filteredCat, X.markedObj⟩
  map f := ⟨(FilteredCat.cut _ _ h).map f.underlying, f.preservesMarks⟩
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev collapse : IndexedFiltered c I ⥤ IndexedFiltered c.unfiltered I :=
  cut _ _ (fun _ h => h)

lemma homotopical_cut (h : c.weights ⊆ d.weights) : Homotopical (cut (I := I) c d h) :=
  fun _ _ f w => weakEq_markedSubcat.mpr fun i j =>
    (f.underlying.filteredMap _ _).cut_weakEq d (weakEq_markedSubcat.mp w i j)

lemma homotopical_collapse : Homotopical (collapse (c := c) (I := I)) := homotopical_cut _

def grading (c d : GradingBounds) (u : Weight) (h : FilteredCat.ShiftAllowed c d u) :
    IndexedFiltered c I ⥤ IndexedFiltered d I where
  obj X := ⟨(FilteredCat.grading _ _ _ h).obj X.filteredCat, X.markedObj⟩
  map f := ⟨(FilteredCat.grading _ _ _ h).map f.underlying, f.preservesMarks⟩
  map_id X := ext ((FilteredCat.grading _ _ _ h).map_id X.filteredCat)
  map_comp f g := ext ((FilteredCat.grading _ _ _ h).map_comp f.underlying g.underlying)

lemma firstShift : FilteredCat.ShiftAllowed .filtered .graded (1, 0) := by
  intro w hw n
  change w = 0 at hw
  subst w
  change ((0 : Weight) + n • (1, 0)).2 = 0
  simp

lemma secondShift : FilteredCat.ShiftAllowed .gradedFiltered .bigraded (0, 1) :=
  fun _ _ _ => Set.mem_univ _

abbrev firstGr : IndexedFiltered .filtered I ⥤ IndexedFiltered .graded I :=
  grading _ _ _ firstShift

abbrev secondGr : IndexedFiltered .gradedFiltered I ⥤ IndexedFiltered .bigraded I :=
  grading _ _ _ secondShift

lemma weakEq_grading {u : Weight} (h : FilteredCat.ShiftAllowed c d u) (f : X ⟶ Y) :
    WeakEq ((grading _ _ _ h).map f) ↔ WeakEq f := by
  rw [weakEq_trivialFiltration (hx := fun _ _ _ => rfl) (hy := fun _ _ _ => rfl),
      IndexedDG.weakEq_markedSubcat, weakEq_markedSubcat]
  exact forall_congr' fun i => forall_congr' fun j =>
    (f.underlying.filteredMap (X.markedObj i) (X.markedObj j)).weakEq_gr

lemma homotopical_grading {u : Weight} (h : FilteredCat.ShiftAllowed c d u) :
    Homotopical (grading (I := I) _ _ _ h) :=
  fun _ _ f => (weakEq_grading h f).mpr

lemma homotopical_firstGr : Homotopical (firstGr (I := I)) := homotopical_grading _

lemma homotopical_secondGr : Homotopical (secondGr (I := I)) := homotopical_grading _

end IndexedFiltered

namespace PointedCat

variable {c : GradingBounds}

abbrev total : PointedCat c ⥤ BigradedDG.Morita.DGAlgebra :=
  IndexedFiltered.total ⋙ IndexedDG.endAlgebra

abbrev weightZero : PointedCat c ⥤ BigradedDG.Morita.DGAlgebra :=
  IndexedFiltered.weightZero ⋙ IndexedDG.endAlgebra

abbrev zeroPiece : PointedCat c ⥤ BigradedDG.Morita.DGAlgebra :=
  IndexedFiltered.zeroPiece ⋙ IndexedDG.endAlgebra

lemma homotopical_weightZero : Homotopical (weightZero (c := c)) :=
  fun _ _ _ h => IndexedDG.homotopical_endAlgebra (IndexedFiltered.homotopical_weightZero h)

lemma homotopical_zeroPiece : Homotopical (zeroPiece (c := c)) :=
  fun _ _ _ h => IndexedDG.homotopical_endAlgebra (IndexedFiltered.homotopical_zeroPiece h)

end PointedCat

end

end OAI.CategoryTheory.FilteredDG

/-! ## Fiber weights on `IndexedFiltered` -/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG DG

namespace IndexedFiltered

open DG.DGCat.Subcomplexes
variable {c : GradingBounds} {I : Type}

abbrev weight (i j : I) (w : Weight) : IndexedFiltered c I ⥤ Cochain where
  obj X := ((X.filtration i j).weight w).S
  map f := (filteredMap f i j).weight w
  map_id _ := rfl
  map_comp f g := DFunLike.ext _ _ fun x => Subtype.ext
    (DFunLike.congr_fun ((fiber i j).map_comp f g) x.val)

lemma homotopical_weight (i j : I) (w : Weight) : Homotopical (weight (c := c) i j w) :=
  fun _ _ f h => (filteredMap f i j).weakEq_weight
    (IndexedDG.weakEq.mp (homotopical_total h) i j) w

abbrev piece (i j : I) (n : ℕ) (w : Weight) : IndexedFiltered c I ⥤ Cochain where
  obj X := ((X.filtration i j).piece n w).S
  map f := (filteredMap f i j).piece n w
  map_id _ := rfl
  map_comp f g := DFunLike.ext _ _ fun x => Subtype.ext
    (DFunLike.congr_fun ((fiber i j).map_comp f g) x.val)

private lemma weightZero_on {A B : FilteredCat c} (f : A ⟶ B) {a b : A.Obj} {x y : B.Obj}
    (ha : f.underlying.obj a = x) (hb : f.underlying.obj b = y) :
    DGCat.on ((FilteredCat.weightZero c).map f) ha hb = (FilteredCat.filteredMap_on f ha hb).weight
      0 := by
  cases ha; cases hb
  rfl

lemma weightZero_map {X Y : IndexedFiltered c I} (f : X ⟶ Y) (i j : I) :
    (IndexedDG.fiber i j).map (weightZero.map f) = (weight i j 0).map f :=
  weightZero_on f.underlying (f.preservesMarks i) (f.preservesMarks j)

private lemma zeroPiece_on {A B : FilteredCat c} (f : A ⟶ B) {a b : A.Obj} {x y : B.Obj}
    (ha : f.underlying.obj a = x) (hb : f.underlying.obj b = y) :
    DGCat.on ((FilteredCat.zeroPiece c).map f) ha hb = (FilteredCat.filteredMap_on f ha hb).piece 0
      0 := by
  cases ha; cases hb
  rfl

lemma zeroPiece_map {X Y : IndexedFiltered c I} (f : X ⟶ Y) (i j : I) :
    (IndexedDG.fiber i j).map (zeroPiece.map f) = (piece i j 0 0).map f :=
  zeroPiece_on f.underlying (f.preservesMarks i) (f.preservesMarks j)

private lemma grade_on {A B : FilteredCat c} (f : A ⟶ B) {a b : A.Obj} {x y : B.Obj}
    (ha : f.underlying.obj a = x) (hb : f.underlying.obj b = y) :
    DGCat.on ((FilteredCat.grTotal c).map f) ha hb = (FilteredCat.filteredMap_on f ha hb).gr := by
  cases ha; cases hb
  rfl

lemma grading_map {d : GradingBounds} {u : Weight} (h : FilteredCat.ShiftAllowed c d u)
    {X Y : IndexedFiltered c I} (f : X ⟶ Y) (i j : I) :
    (fiber i j).map ((grading _ _ _ h).map f) = (filteredMap f i j).gr :=
  grade_on f.underlying (f.preservesMarks i) (f.preservesMarks j)

end IndexedFiltered

lemma acyclic_iso {X Y : Cochain} (e : Ho.of X ≅ Ho.of Y) :
    Chains.Acyclic X ↔ Chains.Acyclic Y := by
  have h := (isIso_iff_bijective (homologySetHo.map e.hom)).mp inferInstance
  rw [Chains.acyclic_iff, Chains.acyclic_iff]
  let f : Morita.Cohomology X → Morita.Cohomology Y := homologySetHo.map e.hom
  change Function.Bijective f at h
  exact ⟨fun _ => h.surjective.subsingleton, fun _ => h.injective.subsingleton⟩

lemma IndexedFiltered.acyclic_weight_iso {c : GradingBounds} {I : Type} {X Y : IndexedFiltered c I}
    (e : Ho.of X ≅ Ho.of Y) (i j : I) (w : Weight) :
    Chains.Acyclic ((weight i j w).obj X) ↔
      Chains.Acyclic ((weight i j w).obj Y) :=
  acyclic_iso ((homotopical_weight i j w).lift.mapIso e)

end

end OAI.CategoryTheory.FilteredDG

/-! ## `Weight` as left module -/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG DG

open DG.DGCat.Subcomplexes

namespace IndexedFiltered

variable {I : Type} {c : GradingBounds}

abbrev markedWeightZero (X : IndexedFiltered c I) := (weightZero.obj X).dg

private lemma left_mem (X : IndexedFiltered c I) {i j k : I} {w : Weight}
    {a : (fiber j k).obj X} {b : (fiber i j).obj X}
    (ha : a ∈ (X.filtration j k).weightSpace 0) (hb : b ∈ (X.filtration i j).weightSpace w) :
    ((total.obj X).dg.compPair i j k).e a b ∈ (X.filtration i k).weightSpace w := by
  have h := X.filteredCat.comp_eigenspace ha hb
  rw [zero_add] at h
  exact h

def columnRep (X : IndexedFiltered c I) (i : I) (w : Weight) :
    DGModule X.markedWeightZero.toCategory where
  C j := (weight i j w).obj X
  act j k := subpair _ _ _ ((total.obj X).dg.compPair i j k)
    (fun _ _ ha hb => left_mem X ha hb)
  assoc' := fun a b x => Subtype.ext ((total.obj X).dg.assoc a.val b.val x.val)
  unit := fun j x => Subtype.ext ((total.obj X).dg.id_comp i j x.val)

def column (X : IndexedFiltered c I) (i : I) (w : Weight) : Morita.LeftModule X.markedWeightZero :=
  Morita.Bimodule.fromLeft (X.columnRep i w).toLeftModule (X.columnRep i w).unit

variable {X Y : IndexedFiltered c I}

abbrev markedWeightZeroMap (f : X ⟶ Y) :
    X.markedWeightZero.toCategory ⟶ Y.markedWeightZero.toCategory :=
  IndexedDG.markedSubcat.map (weightZero.map f)

def columnMap (i : I) (w : Weight) (f : X ⟶ Y) :
    X.columnRep i w ⟶ DGModule.restrict (markedWeightZeroMap f) (Y.columnRep i w) where
  app j := (weight i j w).map f
  linear := by
    intro j k a x
    show (weight i k w).map f _ =
      ((Y.columnRep i w).act j k).e ((IndexedDG.fiber j k).map (weightZero.map f) a) _
    rw [weightZero_map]
    exact Subtype.ext ((IndexedDG.atMarkedSubcat (total.map f)).map_comp a.val x.val)

lemma weakEq_columnMap (i : I) (w : Weight) {f : X ⟶ Y} (h : WeakEq f) :
    WeakEq (columnMap i w f) :=
  fun j => homotopical_weight i j w h

end IndexedFiltered

namespace PointedCat

variable {c : GradingBounds}

def weightModules (w : Weight) : PointedCat c ⥤ DerivedBimodule.AlgebraModule where
  obj X := ⟨weightZero.obj X, X.columnRep () w⟩
  map f := ⟨weightZero.map f, IndexedFiltered.columnMap () w f⟩
  map_id _ := rfl
  map_comp f g := DerivedBimodule.AlgebraModule.underlyingComplex_ext (weightZero.map_comp f g)
    ((IndexedFiltered.weight () () w).map_comp f g)

lemma homotopical_weightModules (w : Weight) : Homotopical (weightModules (c := c) w) :=
  fun _ _ _ h => ⟨homotopical_weightZero h, IndexedFiltered.weakEq_columnMap () w h⟩

lemma forgetModule_weightModules (w : Weight) {X Y : PointedCat c} (f : DerivedHom X Y) :
    DerivedBimodule.AlgebraModule.homotopical_algebra.map ((homotopical_weightModules w).map f) =
      homotopical_weightZero.map f := by
  refine ((homotopical_weightModules w).hoAction.trans
      DerivedBimodule.AlgebraModule.homotopical_algebra.hoAction).same
    homotopical_weightZero.hoAction ?_ f
  intro X Y f
  rw [HoAction.trans_apply, Homotopical.hoAction_apply, Homotopical.hoAction_apply,
      Homotopical.hoAction_apply,
    Homotopical.map_ho, Homotopical.map_ho, Homotopical.map_ho]
  rfl

end PointedCat

end

end OAI.CategoryTheory.FilteredDG
