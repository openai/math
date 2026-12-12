import OAI.CategoryTheory.DG.DerivedBimodule.MarkCofiber
import OAI.CategoryTheory.FilteredDG.ColumnModule
import OAI.Geometry.ExoticSphere.BigradedTrace.FilteredArrow

/-!
Comparing filtered modules over a fixed map of algebras gives an exhaustive filtration of the
relative cofiber. Iteration identifies its layers in two degrees.
-/

/-! ## Residuals of filtered pairs -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita OAI.CategoryTheory

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace BigradedTrace.LayerBounds

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.DerivedBimodule _root_.CategoryTheory

variable {A B : Morita.DGAlgebra}

structure FiltrationPresentation (x : MarkedClass A B) (e : ℕ → MarkedClass A B) where
  M : Morita.Bimodule A B
  filtration : Morita.SequentialFiltration M
  total : M.zeroMark = x
  layer_class (n) : (filtration.layer n).zeroMark = e n

def FiltrationPresentation.prepend {A B C : Morita.DGAlgebra} {x : MarkedClass B C} {e}
    (w : FiltrationPresentation x e) (p : MarkedClass A B) :
    FiltrationPresentation (p ⋈ₘ x) (fun n => p ⋈ₘ e n) where
  M := p.rep.bimodule ⊚ w.M
  filtration := prependFiltration p.rep.bimodule w.filtration
  total := by
    rw [zeroMarkedClass_right p.rep, p.rep_eq, w.total]
  layer_class n := by
    rw [prependFiltration_layer, zeroMarkedClass_right p.rep, p.rep_eq, w.layer_class]

abbrev toAlgebraModule {A : Morita.DGAlgebra} (M : DGModule A.toCategory) : AlgebraModule :=
  ⟨A, M⟩

abbrev restrictRep {A B : Morita.DGAlgebra} (f : A ⟶ B) (N : DGModule B.toCategory) :
    DGModule A.toCategory :=
  DGModule.restrict (Morita.DGAlgebra.asCategory.map f) N

structure ModuleComparison (f : A ⟶ B) where
  left : DGModule A.toCategory
  right : DGModule B.toCategory
  map : left ⟶ restrictRep f right

namespace ModuleComparison

variable {f : A ⟶ B}

def hom (x : ModuleComparison f) : toAlgebraModule x.left ⟶ toAlgebraModule x.right := ⟨f, x.map⟩

def residual (x : ModuleComparison f) : Morita.LeftModule B := extensionCofiber x.hom

abbrev coneClass (x : ModuleComparison f) := x.residual.zeroMark

abbrev SourceModule (x : ModuleComparison f) : Morita.LeftModule A :=
  module (toAlgebraModule x.left)

abbrev TargetModule (x : ModuleComparison f) : Morita.LeftModule B :=
  module (toAlgebraModule x.right)

abbrev conePairing (x : ModuleComparison f) : cograph f ⊚ x.SourceModule ⟶ x.TargetModule :=
  extensionMap x.hom

structure Map (x y : ModuleComparison f) where
  sourceModule : x.SourceModule ⟶ y.SourceModule
  targetModule : x.TargetModule ⟶ y.TargetModule
  carries (v) :
    y.map.app () (sourceModule.app () () v) = targetModule.app () () (x.map.app () v)

namespace Map
variable {x y : ModuleComparison f} (t : Map x y)

abbrev sourceBarMap := Morita.Bimodule.barMap (𝟙 (cograph f)) t.sourceModule

private lemma natural_slot_agreement {P : Morita.Bimodule B A} {Q R : Morita.LeftModule A}
    {S T : Morita.LeftModule B}
    (d : Morita.BalancedPairing P Q S) (e : Morita.BalancedPairing P R T)
    (w : Q ⟶ R) (u : S ⟶ T)
    (h : ∀ x y, u.app () () ((d.pairing () () ()).e x y) =
      (e.pairing () () ()).e x (w.app () () y)) :
    d.barMap.asHom ≫ u = Morita.Bimodule.barMap (𝟙 P) w ≫ e.barMap.asHom :=
  Morita.Bimodule.app_ext (pairing_square d e (BimoduleMapOver.id _) (BimoduleMapOver.pure w)
      (BimoduleMapOver.pure u)
    (fun _ _ _ a b => h a b))

lemma balance : x.conePairing ≫ t.targetModule = t.sourceBarMap ≫ y.conePairing := by
  refine natural_slot_agreement (extensionPairing x.hom) (extensionPairing y.hom) _ _ ?_
  intro a b
  change t.targetModule.app () () ((x.TargetModule.pairLeft () () ()).e a _) =
    (y.TargetModule.pairLeft () () ()).e a (y.map.app () (t.sourceModule.app () () b))
  rw [t.carries]
  exact t.targetModule.underlying.left_natural ..

def coneMap : x.residual ⟶ y.residual := cofiberMap t.balance

lemma class_eq_of_equivalences (w : WeakEq t.sourceModule) (e : WeakEq t.targetModule) :
    x.coneClass = y.coneClass :=
  zeroMarkedClass_weakEq (cofiberMap_weakEq t.balance (Morita.Bimodule.barMap_weakEquiv
        (WeakEq.id _) w) e)

end Map

private lemma cone_exhaustive
    {X Y : ℕ → Cochain} {Z W : Cochain} {f : ∀ i, Hom (X i) (Y i)}
    {g : Hom Z W} {u : ∀ i, Hom (X i) Z} {v : ∀ i, Hom (Y i) W}
    (h : ∀ i, (v i).comp (f i) = g.comp (u i))
    (hu : ExhaustiveEmbeddings u) (hv : ExhaustiveEmbeddings v) :
    ExhaustiveEmbeddings (fun i => angledMap (u i) (v i) (h i)) where
  injective i := fun _ _ e =>
    Prod.ext (hu.injective i (congrArg Prod.fst e)) (hv.injective i (congrArg Prod.snd e))
  cover z := by
    obtain ⟨i, p⟩ := hu.cover (Prod.fst z)
    obtain ⟨j, q⟩ := hv.cover (Prod.snd z)
    refine ⟨max i j, fun n k => ?_⟩
    obtain ⟨x, r⟩ := p n (le_trans (le_max_left ..) k)
    obtain ⟨y, s⟩ := q n (le_trans (le_max_right ..) k)
    exact ⟨(x, y), Prod.ext r s⟩

private lemma cone_shortExact
    {X Y Z A B C : Cochain} {f : Hom X A} {g : Hom Y B} {h : Hom Z C}
    {u : Hom X Y} {u' : Hom Y Z} {v : Hom A B} {v' : Hom B C}
    (p : v.comp f = g.comp u) (q : v'.comp g = h.comp u')
    (hu : ShortExact u u') (hv : ShortExact v v') :
    ShortExact (angledMap u v p) (angledMap u' v' q) where
  injective := fun _ _ e =>
    Prod.ext (hu.injective (congrArg Prod.fst e)) (hv.injective (congrArg Prod.snd e))

  surjective z := by
    obtain ⟨x, r⟩ := hu.surjective (Prod.fst z)
    obtain ⟨y, s⟩ := hv.surjective (Prod.snd z)
    exact ⟨(x, y), Prod.ext r s⟩
  zero x := Prod.ext (hu.zero _) (hv.zero _)
  exact e := by
    obtain ⟨x, r⟩ := hu.exact (congrArg Prod.fst e)
    obtain ⟨y, s⟩ := hv.exact (congrArg Prod.snd e)
    exact ⟨(x, y), Prod.ext r s⟩

private lemma check {A : Morita.DGAlgebra} {P Q : Morita.LeftModule A} {u v : P ⟶ Q} (h : u = v)
    (x) :
    u.app () () x = v.app () () x := h ▸ rfl

lemma commute {x y z : ModuleComparison f} (u : Map x y) (v : Map y z) (w : Map x z)
    (hw : u.sourceModule ≫ v.sourceModule = w.sourceModule) (he : u.targetModule ≫ v.targetModule =
        w.targetModule) :
    u.coneMap ≫ v.coneMap = w.coneMap := by
  have p : u.sourceBarMap ≫ v.sourceBarMap = w.sourceBarMap := by
    unfold Map.sourceBarMap
    rw [← Morita.Bimodule.barMap_comp, hw, Category.id_comp]
  exact Morita.Bimodule.app_ext fun _ _ x => Prod.ext (check p (Prod.fst x)) (check he (Prod.snd x))

private lemma soft {x y : ModuleComparison f} (u : Map x y) :
    (u.targetModule.app () ()).comp (x.conePairing.app () ()) = (y.conePairing.app () ()).comp
      (u.sourceBarMap.app () ()) :=
  congrArg (fun k => k.app () ()) u.balance

lemma exhaustive {X : ℕ → ModuleComparison f} {y : ModuleComparison f} (u : ∀ n, Map (X n) y)
    (hw : ExhaustiveEmbeddings (fun n => (u n).sourceModule.app () ()))
    (he : ExhaustiveEmbeddings (fun n => (u n).targetModule.app () ())) :
    ExhaustiveEmbeddings (fun n => (u n).coneMap.app () ()) :=
  cone_exhaustive (fun n => soft (u n))
    (exhaustiveEmbeddings_bar (f := fun n => (u n).sourceModule) (fun _ _ => hw) (cograph f) () ())
      he

lemma shortExact {x y z : ModuleComparison f} (u : Map x y) (v : Map y z)
    (hw : ShortExact (u.sourceModule.app () ()) (v.sourceModule.app () ()))
    (he : ShortExact (u.targetModule.app () ()) (v.targetModule.app () ())) :
    ShortExact (u.coneMap.app () ()) (v.coneMap.app () ()) :=
  cone_shortExact (soft u) (soft v)
    (shortExact_bar (cograph f) (i := u.sourceModule) (q := v.sourceModule) (fun _ _ => hw) () ())
      he

structure FilteredModules (x : ModuleComparison f) where
  stage : ℕ → ModuleComparison f
  layer : ℕ → ModuleComparison f
  inclusion (n) : Map (stage n) x
  projection (n) : Map (stage n) (layer n)
  step (n) : Map (stage n) (stage (n+1))

  commW (n) : (step n).sourceModule ≫ (inclusion (n+1)).sourceModule = (inclusion n).sourceModule
  commE (n) : (step n).targetModule ≫ (inclusion (n+1)).targetModule = (inclusion n).targetModule
  exhaustiveW : ExhaustiveEmbeddings (fun n => (inclusion n).sourceModule.app () ())
  exhaustiveE : ExhaustiveEmbeddings (fun n => (inclusion n).targetModule.app () ())
  shortExactW (n) : ShortExact ((step n).sourceModule.app () ()) ((projection (n+1)).sourceModule.app () ())
  shortExactE (n) : ShortExact ((step n).targetModule.app () ()) ((projection (n+1)).targetModule.app () ())
  startW : WeakEq (projection 0).sourceModule
  startE : WeakEq (projection 0).targetModule

namespace FilteredModules

variable {x : ModuleComparison f} (c : FilteredModules x)

def filtration : Filtration x.residual where
  stage n := (c.stage n).residual
  layerSucc n := (c.layer (n+1)).residual
  step n := (c.step n).coneMap
  quotientMap n := (c.projection (n+1)).coneMap
  inclusion n := (c.inclusion n).coneMap
  comm n := commute _ _ _ (c.commW n) (c.commE n)
  exhaustiveEmbeddings _ _ := exhaustive c.inclusion c.exhaustiveW c.exhaustiveE
  shortExact n _ _ := shortExact _ _ (c.shortExactW n) (c.shortExactE n)

def cuts :
    FiltrationPresentation x.coneClass (fun n => (c.layer n).coneClass) :=
  ⟨_, c.filtration.derivedFiltration, rfl, fun
    | 0 => (c.projection 0).class_eq_of_equivalences c.startW c.startE
    | _+1 => rfl⟩

end FilteredModules

variable {A' B' : Morita.DGAlgebra} {g : A' ⟶ B'} {i : A ⟶ A'} {j : B ⟶ B'}

def change (q : ModuleComparison g) (p : f ≫ j = i ≫ g) : ModuleComparison f where
  left := restrictRep i q.left
  right := restrictRep j q.right
  map := {
    app := fun _ => q.map.app ()
    linear := by
      intro _ _ a x
      show _ = (q.right.act () ()).e (Morita.DGAlgebra.chainMap (f ≫ j) a) _
      rw [p]
      exact q.map.linear (Morita.DGAlgebra.chainMap i a) x
  }

private def restrictionSquare (i : A ⟶ A') (M : DGModule A'.toCategory) :
    toAlgebraModule (restrictRep i M) ⟶ toAlgebraModule M :=
  ⟨i, 𝟙 _⟩

lemma change_returns (q : ModuleComparison g) (p : f ≫ j = i ≫ g)
    (hi : WeakEq i) (hj : WeakEq j) :
    q.coneClass = adjointClass (ho j) ⋈ₘ (q.change p).coneClass :=
  extensionCofiber_square (f := (q.change p).hom) (f' := q.hom)
    (i := restrictionSquare i _) (j := restrictionSquare j _)
    (AlgebraModule.underlyingComplex_ext p rfl)
    (cocartesian_weakEq ⟨hi, WeakEq.id _⟩)
    (cocartesian_weakEq ⟨hj, WeakEq.id _⟩)

lemma coneClass_change (q : ModuleComparison g) (p : f ≫ j = i ≫ g)
    (hi : WeakEq i) (hj : WeakEq j) :
    (q.change p).coneClass = adjointClass hj.isoHo.inv ⋈ₘ q.coneClass := by
  rw [q.change_returns p hi hj, ← MarkedClass.assoc, ← adjointClass_comp,
    ← hj.isoHo_hom, Iso.hom_inv_id, adjointClass_id, MarkedClass.unit_compose]

end ModuleComparison
end BigradedTrace.LayerBounds
end

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace BigradedTrace.LayerBounds

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.DerivedBimodule _root_.CategoryTheory

open OAI.CategoryTheory.FilteredDG

variable {c d : GradingBounds} {X Y : PointedCat c} (f : X ⟶ Y)

def comparisonAtWeight (w : Weight) : ModuleComparison (PointedCat.weightZero.map f) where
  left := IndexedFiltered.columnRep X () w
  right := IndexedFiltered.columnRep Y () w
  map := IndexedFiltered.columnMap () w f

def coneClass (w : Weight) : MarkedClass (PointedCat.weightZero.obj Y) OAI.CategoryTheory.BigradedDG.Morita.scalarAlgebra :=
  (extensionCofiber ((PointedCat.weightModules w).map f)).zeroMark

lemma coneClass_iso [HasCofModel (PointedCat c)]
    {X Y : ArrowDiagram (PointedCat c)} (e : Ho.of X ≅ Ho.of Y) (w) :
    coneClass Y.run w = adjointClass (PointedCat.homotopical_weightZero.map (hoEval 1 e.hom)) ⋈ₘ
      coneClass X.run w := by
  induction e using iso_induct with
  | @arr X Y f hf =>
    rw [WeakEq.isoHo_hom, hoEval_ho, Homotopical.map_ho]
    exact extensionCofiber_square (f := (PointedCat.weightModules w).map X.run)
      (f' := (PointedCat.weightModules w).map Y.run)
      (i := (PointedCat.weightModules w).map (f.app 0)) (j := (PointedCat.weightModules w).map (f.app 1))
      (by rw [← Functor.map_comp, ← Functor.map_comp, ArrowDiagram.comm])
      (cocartesian_weakEq (PointedCat.homotopical_weightModules w (WeakEq.app hf 0)))
      (cocartesian_weakEq (PointedCat.homotopical_weightModules w (WeakEq.app hf 1)))

  | symm f ih =>
    rw [ih]
    exact (pull_cancel
      (PointedCat.homotopical_weightZero.lift.mapIso (evalIso 1 f.symm)) _).symm
  | comp f g hf hg =>
    rw [hg, hf, Iso.trans_hom, HoAction.comp, Homotopical.map_comp, adjointClass_comp,
        MarkedClass.assoc]

namespace ComparisonFiltration
variable (s : WeightProgression c d)

abbrev stageZeroIncl (X : PointedCat c) :
    PointedCat.zeroPiece.obj X ⟶ PointedCat.weightZero.obj X :=
  IndexedDG.endAlgebra.map (IndexedFiltered.inclStageZero.app X)

abbrev baseComparison (s : WeightProgression c d) (X : PointedCat c) :
    PointedCat.zeroPiece.obj X ⟶ PointedCat.weightZero.obj (s.grade.obj X) :=
  IndexedDG.endAlgebra.map (s.leadZero X)

lemma stageZeroIncl_square :
    PointedCat.zeroPiece.map f ≫ stageZeroIncl Y = stageZeroIncl X ≫ PointedCat.weightZero.map f :=
  show IndexedDG.endAlgebra.map (IndexedFiltered.zeroPiece.map f) ≫ IndexedDG.endAlgebra.map
    (IndexedFiltered.inclStageZero.app Y) =
      IndexedDG.endAlgebra.map (IndexedFiltered.inclStageZero.app X) ≫ IndexedDG.endAlgebra.map
        (IndexedFiltered.weightZero.map f) from by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg IndexedDG.endAlgebra.map (IndexedFiltered.inclStageZero.naturality f)

lemma baseComparison_square :
    PointedCat.zeroPiece.map f ≫ baseComparison s Y = baseComparison s X ≫ PointedCat.weightZero.map
      (s.grade.map f) :=
  show IndexedDG.endAlgebra.map (IndexedFiltered.zeroPiece.map f) ≫ IndexedDG.endAlgebra.map
    (s.leadZero Y) =
      IndexedDG.endAlgebra.map (s.leadZero X) ≫ IndexedDG.endAlgebra.map
        (IndexedFiltered.weightZero.map (s.grade.map f)) from by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg IndexedDG.endAlgebra.map ((IndexedFiltered.leadZero s.mask).naturality f)

def full : ModuleComparison (PointedCat.zeroPiece.map f) :=
  (comparisonAtWeight f s.source).change (stageZeroIncl_square f)

def layer (n : ℕ) : ModuleComparison (PointedCat.zeroPiece.map f) :=
  (comparisonAtWeight (s.grade.map f) (s.step n)).change (baseComparison_square f s)

def stageModule (X : PointedCat c) (n : ℕ) : DGModule (PointedCat.zeroPiece.obj X).toCategory :=
  ⟨(s.stage X n).underlying.left (), (s.stage X n).unital.b ()⟩

def stage (n : ℕ) : ModuleComparison (PointedCat.zeroPiece.map f) where
  left := stageModule s X n
  right := stageModule s Y n
  map := {
    app _ := (IndexedFiltered.piece () () n s.source).map f
    linear := fun a x => (IndexedFiltered.stepMap f n s.source).left a x
  }

def inclusion (n) : ModuleComparison.Map (stage f s n) (full f s) where
  sourceModule := (columnExtraction ()).mapModule _ (s.toTotal X n)
  targetModule := (columnExtraction ()).mapModule _ (s.toTotal Y n)
  carries _ := rfl

def step (n) : ModuleComparison.Map (stage f s n) (stage f s (n+1)) where
  sourceModule := (columnExtraction ()).mapModule _ (s.stageIncl X n)
  targetModule := (columnExtraction ()).mapModule _ (s.stageIncl Y n)
  carries _ := rfl

private lemma natural_projection (n) (x : (X.filtration () ()).piece n s.source |>.S) :
    (IndexedFiltered.weight () () (s.step n)).map (s.grade.map f)
      ((s.lead X n).app () () x) =
      (s.lead Y n).app () () ((IndexedFiltered.piece () () n s.source).map f x) := by
  refine Subtype.ext ?_
  show (IndexedFiltered.fiber () ()).map ((IndexedFiltered.grading _ _ _ s.mask).map f) _ = _
  rw [IndexedFiltered.grading_map]
  exact (IndexedFiltered.filteredMap f () ()).gr_leadingTerm n x.val x.property.1

def projection (n) : ModuleComparison.Map (stage f s n) (layer f s n) where
  sourceModule := (columnExtraction ()).mapModule _ (s.lead X n)
  targetModule := (columnExtraction ()).mapModule _ (s.lead Y n)
  carries := natural_projection f s n

private lemma we_start {A : Morita.DGAlgebra} {X Y : Morita.LeftModule A} (u : X ⟶ Y)
    (p : IsIso (X := X.c () ()) (u.app () ())) : WeakEq u := fun _ _ => @WeakEq.iso _ _ _ _ _ _ p

def filteredModules : ModuleComparison.FilteredModules (full f s) where
  stage := stage f s
  layer := layer f s
  inclusion := inclusion f s
  projection := projection f s
  step := ComparisonFiltration.step f s
  commW _ := Morita.Bimodule.app_ext fun _ _ _ => rfl
  commE _ := Morita.Bimodule.app_ext fun _ _ _ => rfl
  exhaustiveW := s.exhaustiveEmbeddings X () ()
  exhaustiveE := s.exhaustiveEmbeddings Y () ()
  shortExactW n := s.shortExact X n () ()
  shortExactE n := s.shortExact Y n () ()
  startW := we_start _ (s.iso_lead X () ())
  startE := we_start _ (s.iso_lead Y () ())

def cuts :
    FiltrationPresentation (full f s).coneClass (fun n => (layer f s n).coneClass) :=
  (filteredModules f s).cuts

lemma baseComparison_we (h : s.slope ≠ 0) (X : PointedCat c) : WeakEq (baseComparison s X) :=
  IndexedDG.homotopical_endAlgebra
    (@WeakEq.iso _ _ _ _ _ _ (IndexedFiltered.iso_leadZero s.mask h X))

lemma coneClass_layer (h : s.slope ≠ 0) (n) :
    (layer f s n).coneClass =
      adjointClass (baseComparison_we s h Y).isoHo.inv ⋈ₘ coneClass (s.grade.map f) (s.step n) :=
  (comparisonAtWeight _ _).coneClass_change (baseComparison_square f s)
    (baseComparison_we s h X) (baseComparison_we s h Y)

def layerClass_cuts (h : s.slope ≠ 0) :
    FiltrationPresentation (full f s).coneClass
      (fun n => adjointClass (baseComparison_we s h Y).isoHo.inv ⋈ₘ
        coneClass (s.grade.map f) (s.step n)) := by
  have k := cuts f s
  simp only [coneClass_layer f s h] at k
  exact k

lemma coneClass_full (hx : WeakEq (stageZeroIncl X)) (hy : WeakEq (stageZeroIncl Y)) :
    (full f s).coneClass =
      adjointClass hy.isoHo.inv ⋈ₘ coneClass f s.source :=
  (comparisonAtWeight _ _).coneClass_change (stageZeroIncl_square f) hx hy

end ComparisonFiltration
end BigradedTrace.LayerBounds
end

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace BigradedTrace.LayerBounds

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.DerivedBimodule _root_.CategoryTheory

open OAI.CategoryTheory.FilteredDG

structure DoubleFiltration {A B : Morita.DGAlgebra} (x : MarkedClass A B)
    (e : ℕ → ℕ → MarkedClass A B) where
  first : ℕ → MarkedClass A B
  outer : FiltrationPresentation x first
  inner (p) : FiltrationPresentation (first p) (e p)

def DoubleFiltration.prepend {A B C : Morita.DGAlgebra} {x : MarkedClass B C} {e}
    (h : DoubleFiltration x e) (a : MarkedClass A B) :
    DoubleFiltration (a ⋈ₘ x) (fun p n => a ⋈ₘ e p n) := by
  obtain ⟨y, hy, he⟩ := h
  exact ⟨_, hy.prepend _, fun p => (he p).prepend _⟩

variable {R S : ComparisonData Unit} (t : FilteredMap R S)

open ComparisonFiltration

abbrev firstColumn (R : ComparisonData Unit) :=
  restrictRep (stageZeroIncl R.first) (IndexedFiltered.columnRep R.first () 0)

def columnToInclusion (R : ComparisonData Unit) :
    toAlgebraModule (firstColumn R) ⟶ graphModuleFunctor.obj (zeroInclusionArrow R) where
  base := 𝟙 _
  hom := {
    app _ := (WeightProgression.diagonalMap R.first).app () ()
    linear := fun _ _ => rfl
  }

lemma columnToInclusion_we (R : ComparisonData Unit) : WeakEq (columnToInclusion R) := by
  rw [AlgebraModule.weakEq]
  exact ⟨WeakEq.id _, @WeakEq.iso _ _ _ _ _ _ (WeightProgression.iso_diagonalMap R.first () ())⟩

lemma inclusion_coneClass : squareCofiber t.zeroInclusion = (full t.firstMap .first).coneClass := by
  have e : (full t.firstMap .first).hom ≫ columnToInclusion S = columnToInclusion R ≫ graphModuleFunctor.map t.zeroInclusion := by
    refine AlgebraModule.underlyingComplex_ext ?_ ?_
    · exact (Category.comp_id (PointedCat.zeroPiece.map t.firstMap)).trans (Category.id_comp _).symm
    · rfl
  refine (extensionCofiber_square e (cocartesian_weakEq (columnToInclusion_we R))
      (cocartesian_weakEq (columnToInclusion_we S))).trans ?_
  show adjointClass (ho (𝟙 _)) ⋈ₘ _ = _
  rw [ho_id, adjointClass_id, MarkedClass.unit_compose]
  rfl

namespace BaseComparison

lemma firstSlope_ne_zero : WeightProgression.first.slope ≠ 0 := by decide

lemma secondSlope_ne_zero (p) : (WeightProgression.second p).slope ≠ 0 := by
  change ((0, 1) : Weight) ≠ 0; decide

abbrev firstBaseIso (S : ComparisonData Unit) :=
  (baseComparison_we WeightProgression.first firstSlope_ne_zero S.first).isoHo

def baseComparison (S : ComparisonData Unit) :
    Ho.of (PointedCat.weightZero.obj (IndexedFiltered.firstGr.obj S.first)) ≅ Ho.of (PointedCat.weightZero.obj S.second) :=
  PointedCat.homotopical_weightZero.lift.mapIso S.firstComparison

lemma stageZero_quasiIso (S : ComparisonData Unit) : WeakEq (stageZeroIncl S.second) :=
  IndexedDG.homotopical_endAlgebra S.grVerticallyAcyclic.weakEq_inclStageZero

def secondBaseIso (S : ComparisonData Unit) :
    Ho.of (PointedCat.zeroPiece.obj S.second) ≅ Ho.of (PointedCat.weightZero.obj S.second) :=
  (stageZero_quasiIso S).isoHo

abbrev secondLayerIso (S : ComparisonData Unit) :=
  (baseComparison_we (WeightProgression.second 0) (secondSlope_ne_zero 0) S.second).isoHo

private lemma paste {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X Y Z W V : C}
    (i : X ≅ Y) (j : Y ≅ Z) (k : W ≅ Z) (l : W ≅ V)
    {i' : F.obj X ≅ F.obj Y} {j' : F.obj Y ≅ F.obj Z}
    {k' : F.obj W ≅ F.obj Z} {l' : F.obj W ≅ F.obj V}
    (hi : F.map i.hom = i'.hom) (hj : F.map j.hom = j'.hom)
    (hk : F.map k.hom = k'.hom) (hl : F.map l.hom = l'.hom) :
    F.mapIso (l.symm ≪≫ k ≪≫ j.symm ≪≫ i.symm) =
      l'.symm ≪≫ k' ≪≫ j'.symm ≪≫ i'.symm := by
  rw [← (Iso.ext hi : F.mapIso i = i'), ← (Iso.ext hj : F.mapIso j = j'),
    ← (Iso.ext hk : F.mapIso k = k'), ← (Iso.ext hl : F.mapIso l = l')]
  ext
  simp only [Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom, Functor.map_comp]
  rfl

private lemma map_endAlgebra_iso {X Y : IndexedDG Unit} (f : X ⟶ Y) (h : WeakEq f) :
    IndexedDG.homotopical_endAlgebra.lift.map h.isoHo.hom =
      (IndexedDG.homotopical_endAlgebra h).isoHo.hom :=
  IndexedDG.homotopical_endAlgebra.map_ho f

lemma comparison_eq_comp (S : ComparisonData Unit) :
    S.algebraIso = (secondLayerIso S).symm ≪≫ secondBaseIso S ≪≫
      (BaseComparison.baseComparison S).symm ≪≫ (firstBaseIso S).symm :=
  paste (Z := Ho.of (IndexedFiltered.weightZero.obj S.second)) IndexedDG.homotopical_endAlgebra.lift
    S.firstLead (IndexedFiltered.homotopical_weightZero.lift.mapIso S.firstComparison)
    S.grVerticallyAcyclic.weakEq_inclStageZero.isoHo S.secondLead
    (i' := firstBaseIso S) (j' := BaseComparison.baseComparison S) (k' := secondBaseIso S)
      (l' := secondLayerIso S)
    (map_endAlgebra_iso _ _) (PointedCat.endAlgebra_weightZero S.firstComparison.hom)
      (map_endAlgebra_iso _ _) (map_endAlgebra_iso _ _)

end BaseComparison

def outer :
    FiltrationPresentation (squareCofiber t.zeroInclusion) (fun p =>
      adjointClass (BaseComparison.firstBaseIso S).inv ⋈ₘ coneClass (IndexedFiltered.firstGr.map t.firstMap) (p,0)) := by
  rw [inclusion_coneClass]
  exact layerClass_cuts t.firstMap .first BaseComparison.firstSlope_ne_zero

def inner (p) :
    FiltrationPresentation (adjointClass (BaseComparison.secondBaseIso S).inv ⋈ₘ coneClass
        t.secondMap (p, 0))
      (fun n => adjointClass (BaseComparison.secondLayerIso S).inv ⋈ₘ coneClass t.filtration
          (p, n)) := by
  have h :=
    layerClass_cuts t.secondMap (WeightProgression.second p) (BaseComparison.secondSlope_ne_zero p)
  rw [coneClass_full _ _ (BaseComparison.stageZero_quasiIso R)
      (BaseComparison.stageZero_quasiIso S)] at h
  exact h

variable [HasCofModel (PointedCat .graded)]

lemma base_coneClass (p) :
    coneClass t.secondMap (p, 0) =
      adjointClass (BaseComparison.baseComparison S).hom ⋈ₘ coneClass
        (IndexedFiltered.firstGr.map t.firstMap) (p, 0) := by
  have h := coneClass_iso t.comparison (p, 0)
  rw [t.right] at h
  exact h

omit [HasCofModel (PointedCat .graded)] in
private def compose {A B C D E : Morita.DGAlgebra}
    (a : Ho.of A ≅ Ho.of B) (b : Ho.of B ≅ Ho.of C)
    (c : Ho.of D ≅ Ho.of C) (d : Ho.of D ≅ Ho.of E)
    (x : MarkedClass A Morita.scalarAlgebra)
    (y : ℕ → MarkedClass B Morita.scalarAlgebra) (z : ℕ → MarkedClass C Morita.scalarAlgebra)
      (u : ℕ → ℕ → MarkedClass E Morita.scalarAlgebra)
    (h : FiltrationPresentation x (fun p => adjointClass a.inv ⋈ₘ y p))
    (k : ∀ p, FiltrationPresentation (adjointClass c.inv ⋈ₘ z p)
        (fun n => adjointClass d.inv ⋈ₘ u p n))
    (e : ∀ p, z p = adjointClass b.hom ⋈ₘ y p) :
    DoubleFiltration x
      (fun p n => adjointClass (d.symm ≪≫ c ≪≫ b.symm ≪≫ a.symm).hom ⋈ₘ u p n) := by
  refine ⟨_, h, fun p => ?_⟩
  have f := (k p).prepend (adjointClass (c.hom ≫ b.inv ≫ a.inv))
  rw [e] at f
  simp only [← MarkedClass.assoc, ← adjointClass_comp, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id_assoc] at f
  exact f

def doubleFiltration :
    DoubleFiltration (squareCofiber t.zeroInclusion)
      (fun p n => adjointClass S.algebraIso.hom ⋈ₘ coneClass t.filtration (p, n)) := by
  rw [BaseComparison.comparison_eq_comp]
  exact compose (BaseComparison.firstBaseIso S) (BaseComparison.baseComparison S)
    (BaseComparison.secondBaseIso S) (BaseComparison.secondLayerIso S)
    (squareCofiber t.zeroInclusion)
    (fun p => coneClass (IndexedFiltered.firstGr.map t.firstMap) (p, 0))
    (fun p => coneClass t.secondMap (p, 0))
    (fun p n => coneClass t.filtration (p, n))
    (outer t) (inner t) (base_coneClass t)

end BigradedTrace.LayerBounds
end

end OAI.Geometry.ExoticSphere
