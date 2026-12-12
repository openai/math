import OAI.CategoryTheory.GroupoidCoefficients.FreeFactors
import OAI.CategoryTheory.GroupoidCoefficients.GradedWeightActions

/-!
Base change and pullback of filtered coefficient diagrams. Tensor compatibility yields their Segal
maps.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory DG FilteredDG OAI.Geometry.Skein.EnhancedSewing

set_option backward.isDefEq.respectTransparency false

attribute [local instance] DGCat.relativeDK

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
variable {P N : Type} [Group P] [Group N]
variable {S : DilationGroup P} {R : DilationGroup N} {h : PhaseMode}
variable {X Y Z : PresentedGroupoid}

namespace GroupoidSystem.Map

variable {D D' : GroupoidSystem S}

lemma ceAlgebra_formTensor (m : D.Hom D') (B : GroupSplitting h S R) (X : PresentedGroupoid) (t a) :
    (m.ceAlgebra (.id B) X).h ((D.algebra X).formTensor (B.productGroup _) t a) =
      (D'.algebra X).formTensor (B.productGroup _) t ((m.step X).h a) := by
  change (D'.algebra X).formTensor _ ((SemidirectProduct.Map.id (B.productGroup X.V)).forms t) _ = _
  rw [SemidirectProduct.Map.forms_id]
  rfl

end GroupoidSystem.Map

namespace CoefficientSystem

variable (O : GroupoidCoefficients.CoefficientSystem S) (B : GroupSplitting h S R)

def weightEndomorphism (X : PresentedGroupoid) :
    WeightEndomorphism (O.groupoidSystem.ceAlgebra B X).dg (O.groupoidSystem.ceAlgebra B X).ρ where
  operator := (O.weights.ceAlgebra (.id B) X).h
  dmap := (O.weights.ceAlgebra (.id B) X).dmap
  equiv := (O.weights.ceAlgebra (.id B) X).intertwine
  diagonalizable := (O.diagonalizable X).tensor_of (U := (productGroup R X.V).Form True)
    (O.weights.ceAlgebra_formTensor B X)

lemma weightedEndomorphism (X : PresentedGroupoid) :
    WeightedEndomorphism (O.weights.component (.id B) X) :=
  (O.weightEndomorphism B X).weightedEndomorphism (O.groupoidSystem.ceAlgebra B
      X).equivariantStructure LabelledWord.representation

def filteredCategory (X : PresentedGroupoid) : FilteredCat GradingBounds.bigraded :=
  (O.weightedEndomorphism B X).filteredCategory

def mapFiltered (F : X.V ⥤ Y.V) : O.filteredCategory B X ⟶ O.filteredCategory B Y :=
  (O.weightedEndomorphism B X).lift (O.weightedEndomorphism B Y) (O.groupoidSystem.mapCategory B F)
    (O.weights.enter_mapCategory (.id B) F).symm

lemma mapFiltered_comp (F : X.V ⥤ Y.V) (G : Y.V ⥤ Z.V) :
    O.mapFiltered B (F ⋙ G) = O.mapFiltered B F ≫ O.mapFiltered B G :=
  FilteredCat.hom_ext (O.groupoidSystem.mapCategory_comp B F G)

lemma capturesBase (X : PresentedGroupoid) :
    (O.weightedEndomorphism B X).CapturesBase (O.includeFunctions.component (.id B) X) :=
  (O.weightEndomorphism B X).capturesBase (O.groupoidSystem.ceAlgebra B X).equivariantStructure
    LabelledWord.representation
    ((functionSystem S).ceAlgebra B X).equivariantStructure (O.includeFunctions.ceAlgebra
        (.id B) X).dmap
    (O.includeFunctions.ceAlgebra (.id B) X).intertwine
    ((O.identifiesEigenspace X).tensor_of (U := (productGroup R X.V).Form True)
      (O.diagonalizable X) (O.weights.ceAlgebra_formTensor B X) (O.includeFunctions.ceAlgebra_formTensor B X))

def baseMap (X : PresentedGroupoid) :
    (functionSystem S).dgCategory B X ⟶ (FilteredCat.weightZero _).obj (O.filteredCategory B X) :=
  (O.capturesBase B X).toBase

instance baseMap_iso (X : PresentedGroupoid) : IsIso (O.baseMap B X) :=
  (O.capturesBase B X).toBase_iso

lemma baseMap_square (F : X.V ⥤ Y.V) :
    O.baseMap B X ≫ (FilteredCat.weightZero _).map (O.mapFiltered B F) =
      (functionSystem S).mapCategory B F ≫ O.baseMap B Y :=
  have := HomRestriction.mono_incl (HomSubcategory.weightZero _) (O.filteredCategory B Y)
  (cancel_mono ((HomSubcategory.weightZero _).incl.app (O.filteredCategory B Y))).mp
    (O.includeFunctions.enter_mapCategory (.id B) F).symm

lemma weight_entries (i j : LabelledWord h X.V)
    (u : (O.groupoidSystem.dgCategory B X).homComplex i j) (w) :
    u ∈ ((O.filteredCategory B X).filtration i j).weightSpace w ↔
    ∀ a b, (O.groupoidSystem.ceAlgebra B X).matrix u a b ∈
      GroupoidCoefficients.eigenspace (O.weightEndomorphism B X).operator.toLinearMap w :=
  (O.weightEndomorphism B X).mem _ LabelledWord.representation i j u w

lemma weight_tip (X : PresentedGroupoid) {n : ℕ} (hn : n ≠ 0) (i j : LabelledWord h X.V) :
    ((O.filteredCategory B X).filtration i j).weightSpace (0, n) = ⊥ := by
  have e :
      GroupoidCoefficients.eigenspace (O.weightEndomorphism B X).operator.toLinearMap (0, n) = ⊥ :=
    (O.diagonalizable X).tensor_eigenspace_eq_bot (U := (productGroup R X.V).Form True)
      (O.weights.ceAlgebra_formTensor B X) ((O.family X).initial_operator hn)
  refine bot_unique fun u hu => show u = 0 from ?_
  exact (O.groupoidSystem.ceAlgebra B X).matrix_ext fun _ _ =>
    e.le ((O.weight_entries B i j u _).mp hu _ _)

variable (E : PresentationDiagram J) (k : O.groupoidSystem.Monoidal)

section

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

private def copy (X : SplitDiagram J C) (obj : J → C) (p : X.obj = obj) :
    SplitDiagram J C where
  obj := obj
  map := by cases p; exact @X.map
  map_id := by cases p; exact X.map_id
  map_comp := by cases p; exact @X.map_comp
  unit := by cases p; exact @X.unit
  unit_natural := by cases p; exact @X.unit_natural
  split := by cases p; exact @X.split
  natural := by cases p; exact @X.natural
  flip := by cases p; exact @X.flip
  cons := by cases p; exact @X.cons
  coassoc := by cases p; exact @X.coassoc

private def copyApp {X Y : SplitDiagram J C} (f : X ⟶ Y)
    (app : ∀ x, X.obj x ⟶ Y.obj x) (p : f.app = app) :
    X ⟶ Y where
  app := app
  natural := by cases p; exact @f.natural
  unit := by cases p; exact @f.unit
  split := by cases p; exact @f.split

end

def dgDiagram : SplitDiagram J DGCat :=
  copy (O.groupoidSystem.dgDiagram B E k)
    (fun x => O.groupoidSystem.dgCategory B (E.presentedGroupoid x)) rfl

def intervalWeights : O.dgDiagram B E k ⟶ O.dgDiagram B E k :=
  copyApp (O.weights.onto (.id B) E k k (O.groupoidSystem.allowsIdentity J)
      (O.groupoidSystem.allowsIdentity J))
    (fun x => O.weights.component (.id B) (E.presentedGroupoid x)) rfl

lemma weightedDiagram : WeightedDiagram (O.intervalWeights B E k) :=
  fun x => O.weightedEndomorphism B (E.presentedGroupoid x)

def filteredDiagram : SplitDiagram J (FilteredCat GradingBounds.bigraded) :=
  (O.weightedDiagram B E k).filteredDiagram

lemma filteredDiagram_map {x y : J} {f : x ⟶ y} (hf : Active f) :
    (O.filteredDiagram B E k).map hf = O.mapFiltered B (E.forwardMap hf) :=
  FilteredCat.hom_ext (O.groupoidSystem.dgDiagram_map B E k hf)

lemma filteredDiagram_segal : (O.filteredDiagram B E k).Segal :=
  fun _ _ _ _ _ c => (FilteredCat.weakEq_bigraded_iff _).mpr
    (O.groupoidSystem.weightedDGDiagram_segal B E k (O.groupoidSystem.allowsIdentity J) c)

def forgetFiltration :
    (O.filteredDiagram B E k).postObj (FilteredCat.total _) ≅
      O.groupoidSystem.dgDiagram B E k :=
  (O.weightedDiagram B E k).diagramFiltration.unzip

abbrev totalInclusion :
    functionDiagram B E (.none J) ⟶ O.dgDiagram B E k :=
  O.includeFunctions.onto (.id B) E _ k ((NowhereZero.none J).allowedScaling S)
    (O.groupoidSystem.allowsIdentity J)

lemma identifiesBase : (O.weightedDiagram B E k).IdentifiesBase (O.totalInclusion B E k) :=
  fun x => O.capturesBase B (E.presentedGroupoid x)

def baseInclusion :
    functionDiagram B E (.none J) ⟶
      (O.filteredDiagram B E k).postObj (FilteredCat.weightZero _) :=
  copyApp (O.identifiesBase B E k).toBase (fun x => O.baseMap B (E.presentedGroupoid x)) rfl

instance baseInclusion_iso : IsIso (O.baseInclusion B E k) :=
  (O.identifiesBase B E k).toBase_iso

lemma baseInclusion_app (x) :
    (O.baseInclusion B E k).app x = O.baseMap B (E.presentedGroupoid x) := rfl

variable {E} {H : PresentationDiagram J} (m : E.Hom H)

def chain : O.filteredDiagram B E k ⟶ O.filteredDiagram B H k :=
  copyApp ((O.weightedDiagram B E k).liftApp (O.weightedDiagram B H k)
    (O.groupoidSystem.change B k (O.groupoidSystem.allowsIdentity J) m)
    (fun x => (O.weights.enter_mapCategory (.id B) (m.away x)).symm))
    (fun x => O.mapFiltered B (m.away x)) rfl

lemma baseInclusion_square :
    O.baseInclusion B E k ≫ downBase (O.chain B k m) =
      mapDiagram B (.none J) m ≫ O.baseInclusion B H k :=
  SplitDiagram.Hom.ext (funext fun x => O.baseMap_square B (m.away x))

lemma chain_weakEquiv
    (w : ∀ x, WeakEq (O.groupoidSystem.mapCategory B (m.away x))) :
    WeakEq (O.chain B k m) :=
  fun x => (FilteredCat.weakEq_bigraded_iff _).mpr (w x)

namespace TensorStructure

variable {O} {D : CoefficientModule S} (t : O.TensorStructure D) (L : SlotSystem J)

private lemma compared {X Y A B : SplitDiagram J DG.DGCat}
    {d : X ⟶ X} {e : Y ⟶ Y} {h : WeightedDiagram d} {k : WeightedDiagram e}
    {f : A ⟶ X} {g : B ⟶ Y}
    (r : h.IdentifiesBase f) (s : k.IdentifiesBase g)
    (i : A ⟶ B) (u : X ≅ Y)
    (p : f ≫ u.hom = i ≫ g) (q : d ≫ u.hom = u.hom ≫ e) :
    ∃ j : h.filteredDiagram ≅ k.filteredDiagram, r.toBase ≫ downBase j.hom = i ≫ s.toBase := by
  have q' : e ≫ u.inv = u.inv ≫ d := by
    rw [← cancel_mono u.hom, Category.assoc, Category.assoc, q]
    simp
  refine ⟨{
    hom := h.lift k u.hom q
    inv := k.lift h u.inv q'
    hom_inv_id := SplitDiagram.Hom.ext (funext fun x => FilteredCat.hom_ext
      (congrArg (fun t : X ⟶ X => t.app x) u.hom_inv_id))
    inv_hom_id := SplitDiagram.Hom.ext (funext fun x => FilteredCat.hom_ext
      (congrArg (fun t : Y ⟶ Y => t.app x) u.inv_hom_id))
  }, WeightedDiagram.toBase_square _ _ _ _ (fun x => ?_)⟩
  exact congrArg (fun t : A ⟶ Y => t.app x) p

private lemma component_comp {G : Type} [Group G] {O : CoordinateRing G}
    {L : SlotSystem J} {A D E : TensorCoefficients J}
    (p : MatrixLabels L O) {α : A.Action L O} {β : D.Action L O} {γ : E.Action L O}
    (f : A.Hom D) (hf : f.Equivariant L.id α β)
    (g : D.Hom E) (hg : g.Equivariant L.id β γ)
    (i : A.Hom E) (hi : i.Equivariant L.id α γ)
    (k : ∀ x a, g.app x (f.app x a) = i.app x a) :
    f.matrixDiagram p.id hf ≫ g.matrixDiagram p.id hg = i.matrixDiagram p.id hi := by
  refine SplitDiagram.Hom.ext (funext fun x => DGCat.hom_ext (fun _ => rfl) ?_)
  intro a b
  apply DFunLike.ext
  intro z
  exact Subtype.ext (Matrix.ext (fun _ _ => k _ _))

private lemma matrixDiagram_forms_comp {G : Type} [Group G] {O : CoordinateRing G}
    {L : SlotSystem J} {T : DilationCharacter J} {D E : CommutativeCoefficients J}
    (p : MatrixLabels L O) (B : SemidirectProduct S R O)
    {α : D.SplitAction L T S} {β : E.SplitAction L T S}
    (f : D.Hom E) (hf : f.SplitEquivariant (fun _ v => v) α β) :
    (α.forms B).matrixDiagram p.id (α.equivariant_forms B) ≫
      (f.coefficientFormsCoeff B hf).matrixDiagram p.id (f.equivariant_coefficientFormsCoeff B hf) =
      (β.forms B).matrixDiagram p.id (β.equivariant_forms B) := by
  refine component_comp p _ _ _ _ _ _ ?_
  intro x u
  change (f.coefficientFormsCoeff B hf).app x (α.pureTensor B x u 1) =
    β.pureTensor B x u 1
  rw [f.coefficientFormsCoeff_pureTensor, map_one (f.app x)]

variable (O)

lemma toFunctionDiagram_totalInclusion (E : PresentationDiagram J) (k : O.groupoidSystem.Monoidal) :
    toFunctionDiagram B E (.none J) ≫ O.totalInclusion B E k =
      O.groupoidSystem.includeCoefficients B E k (O.groupoidSystem.allowsIdentity J) :=
  matrixDiagram_forms_comp (LabelledWord.wordRepresentations h E.toSlotSystem) B
    (O.includeFunctions.algebraDiagram E (functionSystem_monoidal S) k _
        (O.groupoidSystem.allowsIdentity J))
    (O.includeFunctions.gaugeCompatible E (functionSystem_monoidal S) k
        ((NowhereZero.none J).allowedScaling S) (O.groupoidSystem.allowsIdentity J))

variable {O}

lemma exists_filteredIso :
    ∃ u : (t.weightedDiagramData L).filteredDiagram B ≅ O.filteredDiagram B
      (.discrete L) t.monoidal,
      (t.weightedDiagramData L).includeBase B ≫ downBase u.hom =
        toFunctionDiagram B (.discrete L) (.none J) ≫ O.baseInclusion B (.discrete L) t.monoidal :=
  compared
    ((t.weightedDiagramData L).weightAction.identifiesBase_base B
        (LabelledWord.wordRepresentations h L)
      (fun x => ((t.weightedDiagramData L).weightSplitting x).weighted.ground))
    (O.identifiesBase B (.discrete L) t.monoidal) (toFunctionDiagram B (.discrete L) (.none J))
    (.refl _)
    (toFunctionDiagram_totalInclusion O B (.discrete L) t.monoidal).symm
    rfl

end TensorStructure

end CoefficientSystem

namespace WeightedDiagramData

variable {D : CoefficientModule S} {L : SlotSystem J} (g : WeightedDiagramData D L)

lemma filteredBy_segal {G : Type} [Group G] {O : CoordinateRing G}
    (s : SemidirectProduct S R O) (p : MatrixLabels L O)
    (h : p.Spanning) :
    (g.filteredBy s p).Segal :=
  fun _ _ _ _ _ c => (FilteredCat.weakEq_bigraded_iff _).mpr
    ((g.gauge.reductiveAction s).segal p h c)

lemma filteredDiagram_segal (B : GroupSplitting h S R) : (g.filteredDiagram B).Segal :=
  g.filteredBy_segal _ _ (fun _ _ _ _ _ => LabelledWord.tag_surjective L h)

end WeightedDiagramData

end

end OAI.CategoryTheory.GroupoidCoefficients

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open _root_.CategoryTheory MonoidalCategory DG FilteredDG

set_option backward.isDefEq.respectTransparency false

universe u v u' v'
variable {I : Type u'} [Category.{v'} I] [HasProjections I]
variable {J : Type u} [Category.{v} J] [HasProjections J]
variable {F : I ⥤ J} (p : PreservesCuts F)

namespace WeightedDiagram
variable {X : SplitDiagram J DG.DGCat} {Y : SplitDiagram I DG.DGCat} {d : X ⟶ X} {e : Y ⟶ Y}

lemma pullback (h : WeightedDiagram d) : WeightedDiagram ((p.pull DG.DGCat).map d) := fun _ => h _

def pullbackLift (h : WeightedDiagram d) (k : WeightedDiagram e) (f : p.pullObj X ⟶ Y)
    (q : ∀ i, d.app (F.obj i) ≫ f.app i = f.app i ≫ e.app i) :
    p.pullObj h.filteredDiagram ⟶ k.filteredDiagram :=
  (h.pullback p).liftApp k f q

end WeightedDiagram

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
variable {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]
variable {G : C ⥤ D} [G.Braided] {X : SplitDiagram J C} {Y : SplitDiagram J D}

def pullToPost (f : Y ⟶ X.postObj G) :
    p.pullObj Y ⟶ (p.pullObj X).postObj G :=
  (p.pull D).map f

lemma pullToPost_app (f : Y ⟶ X.postObj G) (i) :
    (pullToPost p f).app i = f.app (F.obj i) := rfl

instance (f : Y ⟶ X.postObj G) [IsIso f] : IsIso (pullToPost p f) :=
  inferInstanceAs (IsIso ((p.pull D).map f))

def pullPostIso (f : X.postObj G ≅ Y) :
    (p.pullObj X).postObj G ≅ p.pullObj Y :=
  (p.pull D).mapIso f

end

open OAI.Geometry.Skein.EnhancedSewing OAI.RepresentationTheory.Graded

variable {P N : Type} [Group P] [Group N]
variable {S : DilationGroup P} {R : DilationGroup N} {h : PhaseMode}

namespace CoefficientSystem

variable (O : GroupoidCoefficients.CoefficientSystem S) (B : GroupSplitting h S R)
  (E : PresentationDiagram J)
variable (k : O.groupoidSystem.Monoidal)

def baseInclusionUp :
    p.pullObj (functionDiagram B E (.none J)) ⟶
      (p.pullObj (O.filteredDiagram B E k)).postObj (FilteredCat.weightZero _) :=
  pullToPost p (O.baseInclusion B E k)

instance : IsIso (O.baseInclusionUp p B E k) :=
  inferInstanceAs (IsIso (pullToPost p (O.baseInclusion B E k)))

private def eqToHomOfComponents {X Y : SplitDiagram I DG.DGCat} (e : X = Y)
    (a : ∀ i, X.obj i ⟶ Y.obj i)
    (q : ∀ i, a i = eqToHom (congrArg (fun Z : SplitDiagram I DG.DGCat => Z.obj i) e)) :
    X ⟶ Y where
  app := a
  natural := by cases e; intros; simp [q]
  unit := by cases e; intros; simp [q]
  split := by cases e; intros; simp [q]

private def pullTotal :
    p.pullObj (O.dgDiagram B E k) ⟶ O.dgDiagram B (E.pull p) k :=
  eqToHomOfComponents (O.groupoidSystem.weightedDGDiagram_pull B E k
      (O.groupoidSystem.allowsIdentity J) p)
    (fun i => 𝟙 (O.groupoidSystem.dgCategory B (E.presentedGroupoid (F.obj i)))) (fun _ => rfl)

def pullbackComparison :
    p.pullObj (O.filteredDiagram B E k) ⟶ O.filteredDiagram B (E.pull p) k :=
  WeightedDiagram.pullbackLift p (O.weightedDiagram B E k) (O.weightedDiagram B (E.pull p) k)
    (O.pullTotal p B E k)
    (fun i => (Category.comp_id (O.weights.component (.id B) (E.presentedGroupoid (F.obj i)))).trans
      (Category.id_comp _).symm)

instance : IsIso (O.pullbackComparison p B E k) :=
  have : ∀ i, IsIso ((O.pullbackComparison p B E k).app i) :=
    fun i => inferInstanceAs (IsIso (𝟙 (O.filteredCategory B (E.presentedGroupoid (F.obj i)))))
  WeightedDiagram.iso_of_apps (O.pullbackComparison p B E k)

private lemma along_id {A B : DG.DGCat} {X Y : FilteredCat GradingBounds.bigraded}
    (f : A ⟶ (FilteredCat.weightZero _).obj X) (g : B ⟶ (FilteredCat.weightZero _).obj Y)
    (r : A ⟶ B) (s : X ⟶ Y)
    (Z : DG.DGCat) (W : FilteredCat GradingBounds.bigraded) (h : Z ⟶
        (FilteredCat.weightZero _).obj W)
    (a : A = Z) (b : B = Z) (x : X = W) (y : Y = W)
    (ef : HEq f h) (eg : HEq g h)
    (er : HEq r (𝟙 Z)) (es : HEq s (𝟙 W)) :
    f ≫ (FilteredCat.weightZero _).map s = r ≫ g := by
  subst A B X Y
  cases ef; cases eg; cases er; cases es
  rw [(FilteredCat.weightZero _).map_id, Category.comp_id, Category.id_comp]

private lemma commSq_of_app {A B : SplitDiagram I DG.DGCat}
    {X Y : SplitDiagram I (FilteredCat GradingBounds.bigraded)}
    (f : A ⟶ X.postObj (FilteredCat.weightZero _)) (g : B ⟶ Y.postObj (FilteredCat.weightZero _))
    (r : A ⟶ B) (s : X ⟶ Y)
    (Z : I → DG.DGCat) (W : I → FilteredCat GradingBounds.bigraded)
    (h : ∀ i, Z i ⟶ (FilteredCat.weightZero _).obj (W i))
    (a : ∀ i, A.obj i = Z i) (b : ∀ i, B.obj i = Z i)
    (x : ∀ i, X.obj i = W i) (y : ∀ i, Y.obj i = W i)
    (ef : ∀ i, HEq (f.app i) (h i)) (eg : ∀ i, HEq (g.app i) (h i))
    (er : ∀ i, HEq (r.app i) (𝟙 (Z i))) (es : ∀ i, HEq (s.app i) (𝟙 (W i))) :
    f ≫ downBase s = r ≫ g :=
  SplitDiagram.Hom.ext (funext fun i => along_id (f.app i) (g.app i) (r.app i) (s.app i)
    _ _ (h i) (a i) (b i) (x i) (y i) (ef i) (eg i) (er i) (es i))

lemma baseInclusionUp_app (i : I) :
    (O.baseInclusionUp p B E k).app i = O.baseMap B (E.presentedGroupoid (F.obj i)) :=
  (pullToPost_app p (O.baseInclusion B E k) i).trans (O.baseInclusion_app B E k (F.obj i))

lemma pull_baseInclusion_app (i : I) :
    HEq ((O.baseInclusion B (E.pull p) k).app i) (O.baseMap B (E.presentedGroupoid (F.obj i))) :=
  (heq_of_eq (O.baseInclusion_app B (E.pull p) k i) :)

lemma line_square
    (r : p.pullObj (functionDiagram B E (.none J)) ⟶ functionDiagram B (E.pull p) (.none I))
    (a : ∀ i, r.app i = 𝟙 ((functionSystem S).dgCategory B (E.presentedGroupoid (F.obj i)))) :
    O.baseInclusionUp p B E k ≫ downBase (O.pullbackComparison p B E k) =
      r ≫ O.baseInclusion B (E.pull p) k := by
  exact commSq_of_app _ _ _ _
    (fun i => (functionSystem S).dgCategory B (E.presentedGroupoid (F.obj i)))
    (fun i => O.filteredCategory B (E.presentedGroupoid (F.obj i)))
    (fun i => O.baseMap B (E.presentedGroupoid (F.obj i)))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => (heq_of_eq (O.baseInclusionUp_app p B E k i) :))
    (O.pull_baseInclusion_app p B E k)
    (fun i => (heq_of_eq (a i) :))
    (fun i => HEq.rfl)

end CoefficientSystem

end

end OAI.CategoryTheory.GroupoidCoefficients

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open DG FilteredDG _root_.CategoryTheory
open OAI.Geometry.Skein.EnhancedSewing OAI.RepresentationTheory.Graded

set_option backward.isDefEq.respectTransparency false
attribute [local instance] DGCat.relativeDK

universe u v u' v'
variable {I : Type u'} [Category.{v'} I] [HasProjections I]
variable {J : Type u} [Category.{v} J] [HasProjections J]

section
variable {c : GradingBounds}
variable {X Y Z : SplitDiagram I (FilteredCat c)}

lemma downBase_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    downBase (f ≫ g) = downBase f ≫ downBase g :=
  (SplitDiagram.post I (FilteredCat.weightZero _)).map_comp f g

instance (f : X ⟶ Y) [IsIso f] : IsIso (downBase f) :=
  inferInstanceAs (IsIso ((SplitDiagram.post I (FilteredCat.weightZero _)).map f))

private lemma paste_squares
    {A B C D : SplitDiagram I DG.DGCat}
    {W : SplitDiagram I (FilteredCat c)}
    {a : A ⟶ B} {b : B ⟶ C} {d : D ⟶ C}
    {s : A ⟶ W.postObj (FilteredCat.weightZero _)}
    {s' : B ⟶ X.postObj (FilteredCat.weightZero _)}
    {s'' : C ⟶ Y.postObj (FilteredCat.weightZero _)}
    {t : D ⟶ Z.postObj (FilteredCat.weightZero _)}
    {i : W ⟶ X} {j : X ⟶ Y}
    (p : s ≫ downBase i = a ≫ s')
    (q : s' ≫ downBase j = b ≫ s'')
    (l : ∃ k : Z ≅ Y, t ≫ downBase k.hom = d ≫ s'')
    (wi : WeakEq i) (wj : WeakEq j)

    {g : DerivedHom A D}
    (h : g ≫ ho d = ho (a ≫ b)) :
    ∃ f : W ⟶ Z, WeakEq f ∧ ho s ≫ ho (downBase f) = g ≫ ho t := by
  obtain ⟨k, hk⟩ := l
  refine ⟨(i ≫ j) ≫ k.inv, (wi.comp wj).comp (WeakEq.iso _), ?_⟩
  have := (WeakEq.iso (downBase k.hom)).isIso
  rw [← cancel_mono (ho (downBase k.hom)), Category.assoc, Category.assoc g,
    ← ho_comp, ← downBase_comp, Category.assoc, k.inv_hom_id, Category.comp_id,
    downBase_comp, ← ho_comp, ← Category.assoc, p, Category.assoc, q,
    ← Category.assoc, ho_comp, ← h, Category.assoc, ← ho_comp, ← hk, ho_comp]

end

namespace CoefficientSystem.TensorStructure

variable {P N : Type} [Group P] [Group N]
variable {S : DilationGroup P} {R : DilationGroup N} {h : PhaseMode}
variable {O : GroupoidCoefficients.CoefficientSystem S} {D : CoefficientModule S}
variable (t : O.TensorStructure D) (B : GroupSplitting h S R)
variable {F : I ⥤ J} (p : PreservesCuts F)
variable (E : PresentationDiagram J) (L : SlotSystem I)

lemma comparison_app
    (r : p.pullObj (functionDiagram B E (.none J)) ⟶ functionDiagram B (E.pull p) (.none I))
    (a : ∀ i, r.app i = 𝟙 ((functionSystem S).dgCategory B (E.presentedGroupoid (F.obj i))))
    (m : (E.pull p).Hom (.discrete L))
    (wm : ∀ i, WeakEq (O.groupoidSystem.mapCategory B (m.away i)))
    (g : DerivedHom (p.pullObj (functionDiagram B E (.none J))) (coefficientDiagram B L (.none I)))
    (h : g ≫ ho (toFunctionDiagram B (.discrete L) (.none I)) =
      ho (r ≫ mapDiagram B (.none I) m)) :
    ∃ f : p.pullObj (O.filteredDiagram B E t.monoidal) ⟶ (t.weightedDiagramData L).filteredDiagram
      B, WeakEq f ∧
      ho (O.baseInclusionUp p B E t.monoidal) ≫ ho (downBase f) =
      g ≫ ho ((t.weightedDiagramData L).includeBase B) :=
  paste_squares
    (O.line_square p B E t.monoidal r a)
    (O.baseInclusion_square B t.monoidal m)
    (t.exists_filteredIso B L)
    (WeakEq.iso _)
    (O.chain_weakEquiv B t.monoidal m wm)
    h

end CoefficientSystem.TensorStructure

end

end OAI.CategoryTheory.GroupoidCoefficients
