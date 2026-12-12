import OAI.CategoryTheory.FilteredDG.ComparisonData
import OAI.CategoryTheory.FilteredDG.GradedTensor
import OAI.CategoryTheory.FilteredDG.HomSubcategory
import OAI.CategoryTheory.FilteredDG.IndexedTensor

/-!
Functorial maps on objects lift monoidal changes of filtration and grading to categories with marked
objects.
-/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory DG
open Functor LaxMonoidal

variable {c d : GradingBounds} {I : Type}

namespace IndexedDG

structure ObjectAction (F : FilteredCat c ⥤ DG.DGCat) where
  onObj : ∀ {A : FilteredCat c}, A.Obj → (F.obj A).Obj
  natural : ∀ {A B} (f : A ⟶ B) (x : A.Obj),
    (F.map f).obj (onObj x) = onObj (f.underlying.obj x)

namespace ObjectAction

variable {F : FilteredCat c ⥤ DG.DGCat} (S : ObjectAction F)

abbrev liftFun : IndexedFiltered c I ⥤ IndexedDG I where
  obj X := ⟨F.obj X.filteredCat, fun i => S.onObj (X.markedObj i)⟩
  map f := ⟨F.map f.underlying, fun i =>
    (S.natural f.underlying _).trans (congrArg S.onObj (f.preservesMarks i))⟩
  map_id X := ext (F.map_id X.filteredCat)
  map_comp f g := ext (F.map_comp f.underlying g.underlying)

section

variable [F.LaxBraided]

structure MonoidalObjects : Prop where
  point : (ε F).obj () = S.onObj (A := 𝟙_ (FilteredCat c)) ()
  pair {A B : FilteredCat c} (x : A.Obj) (y : B.Obj) :
    (μ F A B).obj (S.onObj x, S.onObj y) = S.onObj (A := A⊗B) (x, y)

variable (h : S.MonoidalObjects)
include h

abbrev lax : (S.liftFun (I := I)).LaxBraided where
  ε := ⟨ε F, fun _ => h.point⟩
  μ X Y := ⟨μ F X.filteredCat Y.filteredCat, fun _ => h.pair _ _⟩
  μ_natural_left f Z := ext (μ_natural_left F f.underlying Z.filteredCat)
  μ_natural_right X g := ext (μ_natural_right F X.filteredCat g.underlying)
  associativity X Y Z := ext (associativity F X.filteredCat Y.filteredCat Z.filteredCat)
  left_unitality X := ext (left_unitality F X.filteredCat)
  right_unitality X := ext (right_unitality F X.filteredCat)
  braided X Y := ext (LaxBraided.braided (F := F) X.filteredCat Y.filteredCat)

end

variable [F.Braided]
variable (h : S.MonoidalObjects)
include h

abbrev monoidalCore : (S.liftFun (I := I)).CoreMonoidal where
  εIso := isoMk (Monoidal.εIso F) (fun _ => h.point)
  μIso X Y := isoMk (Monoidal.μIso F X.filteredCat Y.filteredCat) (fun _ => h.pair _ _)
  μIso_hom_natural_left f Z := ext (μ_natural_left F f.underlying Z.filteredCat)
  μIso_hom_natural_right X g := ext (μ_natural_right F X.filteredCat g.underlying)
  associativity X Y Z := ext (associativity F X.filteredCat Y.filteredCat Z.filteredCat)
  left_unitality X := ext (left_unitality F X.filteredCat)
  right_unitality X := ext (right_unitality F X.filteredCat)

abbrev strong : (S.liftFun (I := I)).Braided where
  toMonoidal := (S.monoidalCore h).toMonoidal
  braided X Y := ext (LaxBraided.braided (F := F) X.filteredCat Y.filteredCat)

end ObjectAction
end IndexedDG

namespace IndexedFiltered

structure ObjectAction (F : FilteredCat c ⥤ FilteredCat d) where
  onObj : ∀ {A : FilteredCat c}, A.Obj → (F.obj A).Obj
  natural : ∀ {A B} (f : A ⟶ B) (x : A.Obj),
    (F.map f).underlying.obj (onObj x) = onObj (f.underlying.obj x)

namespace ObjectAction

variable {F : FilteredCat c ⥤ FilteredCat d} (S : ObjectAction F)

abbrev liftFun : IndexedFiltered c I ⥤ IndexedFiltered d I where
  obj X := ⟨F.obj X.filteredCat, fun i => S.onObj (X.markedObj i)⟩
  map f := ⟨F.map f.underlying, fun i =>
    (S.natural f.underlying _).trans (congrArg S.onObj (f.preservesMarks i))⟩
  map_id X := ext (F.map_id X.filteredCat)
  map_comp f g := ext (F.map_comp f.underlying g.underlying)

section

variable [F.LaxBraided]

structure MonoidalObjects : Prop where
  point : (ε F).underlying.obj () = S.onObj (A := 𝟙_ (FilteredCat c)) ()
  pair {A B : FilteredCat c} (x : A.Obj) (y : B.Obj) :
    (μ F A B).underlying.obj (S.onObj x, S.onObj y) = S.onObj (A := A⊗B) (x, y)

variable (h : S.MonoidalObjects)
include h

abbrev lax : (S.liftFun (I := I)).LaxBraided where
  ε := ⟨ε F, fun _ => h.point⟩
  μ X Y := ⟨μ F X.filteredCat Y.filteredCat, fun _ => h.pair _ _⟩
  μ_natural_left f Z := ext (μ_natural_left F f.underlying Z.filteredCat)
  μ_natural_right X g := ext (μ_natural_right F X.filteredCat g.underlying)
  associativity X Y Z := ext (associativity F X.filteredCat Y.filteredCat Z.filteredCat)
  left_unitality X := ext (left_unitality F X.filteredCat)
  right_unitality X := ext (right_unitality F X.filteredCat)
  braided X Y := ext (LaxBraided.braided (F := F) X.filteredCat Y.filteredCat)

end

variable [F.Braided]
variable (h : S.MonoidalObjects)
include h

abbrev monoidalCore : (S.liftFun (I := I)).CoreMonoidal where
  εIso := isoMk (Monoidal.εIso F) (fun _ => h.point)
  μIso X Y := isoMk (Monoidal.μIso F X.filteredCat Y.filteredCat) (fun _ => h.pair _ _)
  μIso_hom_natural_left f Z := ext (μ_natural_left F f.underlying Z.filteredCat)
  μIso_hom_natural_right X g := ext (μ_natural_right F X.filteredCat g.underlying)
  associativity X Y Z := ext (associativity F X.filteredCat Y.filteredCat Z.filteredCat)
  left_unitality X := ext (left_unitality F X.filteredCat)
  right_unitality X := ext (right_unitality F X.filteredCat)

abbrev strong : (S.liftFun (I := I)).Braided where
  toMonoidal := (S.monoidalCore h).toMonoidal
  braided X Y := ext (LaxBraided.braided (F := F) X.filteredCat Y.filteredCat)

end ObjectAction
end IndexedFiltered

namespace IndexedFiltered

abbrev totalObjectAction (c : GradingBounds) : IndexedDG.ObjectAction (FilteredCat.total c) :=
  ⟨id, fun _ _ => rfl⟩

lemma totalPairs (c : GradingBounds) : (totalObjectAction c).MonoidalObjects :=
  ⟨rfl, fun _ _ => rfl⟩

instance (c : GradingBounds) : (total (I := I) (c := c)).LaxBraided :=
  (totalObjectAction c).lax (totalPairs c)

instance (c : GradingBounds) [c.AddClosed] :
    (total (I := I) (c := c)).Braided :=
  (totalObjectAction c).strong (totalPairs c)

abbrev weightZeroObjectAction (c : GradingBounds) :
    IndexedDG.ObjectAction (FilteredCat.weightZero c) :=
  ⟨id, fun _ _ => rfl⟩

lemma weightZeroPairs (c : GradingBounds) : (weightZeroObjectAction c).MonoidalObjects :=
  ⟨rfl, fun _ _ => rfl⟩

instance (c : GradingBounds) :
    (weightZero (I := I) (c := c)).Braided :=
  (weightZeroObjectAction c).strong (weightZeroPairs c)

abbrev stageZeroObjectAction (c : GradingBounds) :
    IndexedDG.ObjectAction (FilteredCat.stageZero c) :=
  ⟨id, fun _ _ => rfl⟩

lemma stageZeroPairs (c : GradingBounds) : (stageZeroObjectAction c).MonoidalObjects :=
  ⟨rfl, fun _ _ => rfl⟩

instance (c : GradingBounds) : (stageZero (I := I) (c := c)).LaxBraided :=
  (stageZeroObjectAction c).lax (stageZeroPairs c)

instance (c : GradingBounds) [c.AddClosed] :
    (stageZero (I := I) (c := c)).Braided :=
  (stageZeroObjectAction c).strong (stageZeroPairs c)

abbrev zeroPieceObjectAction (c : GradingBounds) :
    IndexedDG.ObjectAction (FilteredCat.zeroPiece c) :=
  ⟨id, fun _ _ => rfl⟩

lemma zeroPiecePairs (c : GradingBounds) : (zeroPieceObjectAction c).MonoidalObjects :=
  ⟨rfl, fun _ _ => rfl⟩

instance (c : GradingBounds) :
    (zeroPiece (I := I) (c := c)).Braided :=
  (zeroPieceObjectAction c).strong (zeroPiecePairs c)

abbrev cutObjectAction (c d : GradingBounds) (h : c.weights ⊆ d.weights) :
    IndexedFiltered.ObjectAction (FilteredCat.cut c d h) :=
  ⟨id, fun _ _ => rfl⟩

lemma cutPairs (c d : GradingBounds) (h : c.weights ⊆ d.weights) :
    (cutObjectAction c d h).MonoidalObjects :=
  ⟨rfl, fun _ _ => rfl⟩

instance (c d : GradingBounds) (h : c.weights ⊆ d.weights) : (cut (I := I) c d h).LaxBraided :=
  (cutObjectAction c d h).lax (cutPairs c d h)

instance (c d : GradingBounds) (h : c.weights ⊆ d.weights) [c.TensorCompatible d] :
    (cut (I := I) c d h).Braided :=
  (cutObjectAction c d h).strong (cutPairs c d h)

abbrev gradingObjectAction (c d : GradingBounds) (u : Weight) (h : FilteredCat.ShiftAllowed c d u) :
    IndexedFiltered.ObjectAction (FilteredCat.grading c d u h) :=
  ⟨id, fun _ _ => rfl⟩

lemma gradingPairs (c d : GradingBounds) (u : Weight) (h : FilteredCat.ShiftAllowed c d u) :
    (gradingObjectAction c d u h).MonoidalObjects :=
  ⟨rfl, fun _ _ => rfl⟩

instance (c d : GradingBounds) (u : Weight) (h : FilteredCat.ShiftAllowed c d u) :
    (grading (I := I) c d u h).LaxBraided :=
  (gradingObjectAction c d u h).lax (gradingPairs c d u h)

instance (c d : GradingBounds) (u : Weight) (h : FilteredCat.ShiftAllowed c d u)
    [GradingBounds.UnboundedOrZero c.cutoff] [c.TensorCompatible d] :
    (grading (I := I) c d u h).Braided :=
  (gradingObjectAction c d u h).strong (gradingPairs c d u h)

end IndexedFiltered

end

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open Functor LaxMonoidal

variable {c d : GradingBounds} {u : Weight} {I : Type}

namespace FilteredCat

private lemma via_mono {F G H : FilteredCat c ⥤ DG.DGCat}
    [F.LaxMonoidal] [G.LaxMonoidal] [H.LaxMonoidal]
    (t : F ⟶ G) (i : G ⟶ H) (hi : NatTrans.IsMonoidal i) (m : ∀ X, Mono (i.app X))
    (h : NatTrans.IsMonoidal (t ≫ i)) :
    NatTrans.IsMonoidal t where
  unit := by
    have := m (𝟙_ _)
    rw [← cancel_mono (i.app _), assoc, NatTrans.IsMonoidal.unit (τ := i)]
    exact NatTrans.IsMonoidal.unit (τ := t ≫ i)
  tensor X Y := by
    have := m (X ⊗ Y)
    rw [← cancel_mono (i.app _), assoc, assoc, NatTrans.IsMonoidal.tensor (τ := i),
        tensorHom_comp_tensorHom_assoc]
    exact NatTrans.IsMonoidal.tensor (τ := t ≫ i) X Y

def zeroToCollapse (c : GradingBounds) : zeroPiece c ⟶ collapse c ⋙ weightZero c.unfiltered :=
  inclStageZero c

private lemma via_weightZero (F : FilteredCat c ⥤ FilteredCat d) [F.LaxMonoidal]
    (t : zeroPiece c ⟶ F ⋙ weightZero d)
    (h : NatTrans.IsMonoidal (t ≫ Functor.whiskerLeft F (HomSubcategory.weightZero d).incl)) :
    NatTrans.IsMonoidal t :=
  have : NatTrans.IsMonoidal (HomSubcategory.weightZero d).incl := weightZero_isMonoidal
  via_mono t _ inferInstance (fun _ => HomSubcategory.incl_mono _ _) h

lemma zeroToCollapse_isMonoidal : NatTrans.IsMonoidal (zeroToCollapse c) := by
  apply via_weightZero
  constructor
  · exact DGCat.unit_ext rfl
  · intro X Y
    have : NatTrans.IsMonoidal (HomSubcategory.zeroPiece c).incl := zeroPiece_isMonoidal
    have e : μ (collapse c ⋙ total _) X Y = μ (total c) X Y :=
      cut_μ X Y _
    rw [e]
    exact NatTrans.IsMonoidal.tensor (τ := (HomSubcategory.zeroPiece c).incl) X Y

open OAI.Algebra.BigradedComplex BigradedDG

private lemma tensor_ext {X Y Z : Cochain} {f g : X ⊗ Y ⟶ Z}
    (h : ∀ x y, f ((product X Y).e x y) = g ((product X Y).e x y)) : f = g := by
  refine DFunLike.ext _ _ fun z => ?_
  induction z using Tensor.ind with
  | hp => exact h _ _
  | ha _ _ a b => rw [_root_.map_add,_root_.map_add,a,b]

private abbrev leadAtZero (A : FilteredCat c) (i j : A.Obj) :=
  (A.filtration i j).pieceIncl 0 0 ≫ (A.filtration i j).lead 0

private lemma leadAtZero_tensor (X Y : FilteredCat c) (i j : X.Obj × Y.Obj) :
    (μ (zeroPiece c) X Y).map i j ≫ leadAtZero (X ⊗ Y) i j =
    (leadAtZero X i.1 j.1 ⊗ₘ leadAtZero Y i.2 j.2) ≫ (μ (grTotal c) X Y).map i j := by
  refine tensor_ext (fun x y => ?_)
  exact (grTotal_μ_leadingTerm X Y i j 0 0 x.val y.val x.property.1 y.property.1).symm

private def firstLayerIncl (A : FilteredCat c) : (zeroPiece c).obj A ⟶ (grTotal c).obj A where
  obj := id
  map := leadAtZero A
  map_comp := fun {a b e} x y =>
    (Grade.comp_leadingTerm A a b e 0 0 x.val y.val x.property.1 y.property.1).symm
  map_unit := fun _ => rfl

private lemma firstLayerIncl_tensor (X Y : FilteredCat c) :
    μ (zeroPiece c) X Y ≫ firstLayerIncl (X ⊗ Y) =
      (firstLayerIncl X ⊗ₘ firstLayerIncl Y) ≫ μ (grTotal c) X Y :=
  DGCat.hom_ext (fun _ => rfl) (leadAtZero_tensor X Y)

lemma leadZero_isMonoidal (h : ShiftAllowed c d u) :
    NatTrans.IsMonoidal (leadZero h) := by
  apply via_weightZero
  constructor
  · exact DGCat.unit_ext rfl
  · intro X Y
    have e : μ (grading c d u h ⋙ total _) X Y = μ (grTotal c) X Y :=
      grading_μ h X Y
    rw [e]
    exact firstLayerIncl_tensor X Y

end FilteredCat

namespace IndexedFiltered

def zeroToCollapse : zeroPiece (c := c) (I := I) ⟶ collapse ⋙ weightZero := inclStageZero

end IndexedFiltered

namespace IndexedDG.ObjectAction

section Lift

variable {F G : FilteredCat c ⥤ DG.DGCat} (S : IndexedDG.ObjectAction F)
  (T : IndexedDG.ObjectAction G)

abbrev liftNatTrans (t : F ⟶ G)
    (h : ∀ X x, (t.app X).obj (S.onObj x) = T.onObj x) :
    S.liftFun (I := I) ⟶ T.liftFun where
  app X := ⟨t.app X.filteredCat, fun _ => h _ _⟩
  naturality _ _ f := IndexedDG.ext (t.naturality f.underlying)

variable {S T} [F.LaxBraided] [G.LaxBraided]

lemma liftNatTrans_monoidal (p : S.MonoidalObjects) (q : T.MonoidalObjects)
    {t : F ⟶ G} (a : NatTrans.IsMonoidal t)
    (h : ∀ X x, (t.app X).obj (S.onObj x) = T.onObj x) :
    letI := S.lax (I := I) p
    letI := T.lax (I := I) q
    NatTrans.IsMonoidal (S.liftNatTrans (I := I) T t h) := by
  let := S.lax (I := I) p
  let := T.lax (I := I) q
  exact ⟨IndexedDG.ext (NatTrans.IsMonoidal.unit (τ := t)),
    fun X Y => IndexedDG.ext (NatTrans.IsMonoidal.tensor (τ := t) X.filteredCat Y.filteredCat)⟩

end Lift

variable {F : FilteredCat c ⥤ FilteredCat d} {G : FilteredCat d ⥤ DG.DGCat}

abbrev comp (S : IndexedFiltered.ObjectAction F) (T : IndexedDG.ObjectAction G) :
    IndexedDG.ObjectAction (F ⋙ G) where
  onObj x := T.onObj (S.onObj x)
  natural f x := (T.natural (F.map f) (S.onObj x)).trans (congrArg T.onObj (S.natural f x))

lemma liftNatTrans_comp {H : FilteredCat c ⥤ DG.DGCat}
    [H.LaxBraided] [F.LaxBraided] [G.LaxBraided]
    {R : IndexedDG.ObjectAction H} {S : IndexedFiltered.ObjectAction F}
      {T : IndexedDG.ObjectAction G}
    (r : R.MonoidalObjects) (p : S.MonoidalObjects) (q : T.MonoidalObjects)
    {t : H ⟶ F ⋙ G} (a : NatTrans.IsMonoidal t)
    (h : ∀ X x, (t.app X).obj (R.onObj x) = T.onObj (S.onObj x)) :
    letI := R.lax (I := I) r
    letI := S.lax (I := I) p
    letI := T.lax (I := I) q
    NatTrans.IsMonoidal (show R.liftFun (I := I) ⟶ S.liftFun ⋙ T.liftFun from R.liftNatTrans
        (comp S T) t h) := by
  let := R.lax (I := I) r
  let := S.lax (I := I) p
  let := T.lax (I := I) q
  exact ⟨IndexedDG.ext (NatTrans.IsMonoidal.unit (τ := t)),
    fun X Y => IndexedDG.ext (NatTrans.IsMonoidal.tensor (τ := t) X.filteredCat Y.filteredCat)⟩

end IndexedDG.ObjectAction

namespace IndexedFiltered

lemma leadZero_isMonoidal (h : FilteredCat.ShiftAllowed c d u) :
    NatTrans.IsMonoidal (leadZero (I := I) h) :=
  IndexedDG.ObjectAction.liftNatTrans_comp (zeroPiecePairs c) (gradingPairs c d u h)
    (weightZeroPairs d)
    (FilteredCat.leadZero_isMonoidal h) (fun _ _ => rfl)

lemma zeroToCollapse_isMonoidal :
    NatTrans.IsMonoidal (zeroToCollapse (I := I) (c := c)) :=
  IndexedDG.ObjectAction.liftNatTrans_comp (zeroPiecePairs c)
    (cutPairs c c.unfiltered Set.Subset.rfl) (weightZeroPairs _)
    FilteredCat.zeroToCollapse_isMonoidal (fun _ _ => rfl)

lemma zeroPiece_isMonoidal :
    NatTrans.IsMonoidal (show zeroPiece (c := c) (I := I) ⟶ total from subcategoryIncl
        (HomSubcategory.zeroPiece c)) :=
  IndexedDG.ObjectAction.liftNatTrans_monoidal (zeroPiecePairs c) (totalPairs c)
    FilteredCat.zeroPiece_isMonoidal (fun _ _ => rfl)

end IndexedFiltered

end

end OAI.CategoryTheory.FilteredDG
