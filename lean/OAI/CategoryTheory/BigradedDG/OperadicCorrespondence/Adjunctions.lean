import OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.ModuleRealization
import OAI.CategoryTheory.DG.HasObjectLabels
import OAI.CategoryTheory.DG.MarkedComposition

/-!
We formulate the degree-zero adjunction triangles and transport them through the correspondence.
-/

/-! ## Degree-zero adjunction triangles on a `SplitDiagram` -/

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory DG

open OAI.Algebra.BigradedComplex BigradedDG
open Morita.BundledCategory

section
variable {S U : Morita.BundledCategory}

/-- l then r compose to identity. -/
def MutuallyInverse (l r : BundledHom S) : Prop :=
  ∃ (x y : S) (f : S.cohomology x y) (g : S.cohomology y x),
    l = BundledHom.ofHom f ∧ r = BundledHom.ofHom g ∧ g ⋄ f = S.one x

lemma mutuallyInverse_pair {x y : S} (f : S.cohomology x y) (g : S.cohomology y x) :
    MutuallyInverse (.ofHom f) (.ofHom g) ↔ g ⋄ f = S.one x := by
  refine ⟨?_, fun h => ⟨x, y, f, g, rfl, rfl, h⟩⟩
  rintro ⟨_, _, _, _, lf, rg, h⟩
  cases lf; cases rg; exact h

private lemma over_mutuallyInverse (p : S ⥤ₕ U) {x y : S} (f : S.cohomology x y)
    (g : S.cohomology y x) :
    MutuallyInverse (p.mapBundledHom (.ofHom f)) (p.mapBundledHom (.ofHom g)) ↔
      p.mapCohomology (g ⋄ f) = p.mapCohomology (S.one x) := by
  simp only [QuasiFunctor.mapBundledHom, mutuallyInverse_pair, QuasiFunctor.mapCohomology,
      p.underlying.mapCohomology_mul, p.underlying.mapCohomology_one]

lemma MutuallyInverse.over (p : S ⥤ₕ U) {l r : BundledHom S} (h : MutuallyInverse l r) :
    MutuallyInverse (p.mapBundledHom l) (p.mapBundledHom r) := by
  obtain ⟨_, _, _, _, rfl, rfl, h⟩ := h
  rw [over_mutuallyInverse, h]

end

section
variable {X Y Z : DG.DGCat}

lemma MutuallyInverse.mapClass_map (p : X ⟶ Y) {l r : CohomologyArrow X} (h : MutuallyInverse l r) :
    MutuallyInverse (mapClass p l) (mapClass p r) := by
  rw [← inducedFunctor_over, ← inducedFunctor_over]; exact h.over _

lemma pair_mapClass {p : X ⟶ Y} (hp : FullyFaithful p) {x y : X.bundled}
    (f : X.bundled.cohomology x y) (g : X.bundled.cohomology y x)
    (h : MutuallyInverse (mapClass p (.ofHom f)) (mapClass p (.ofHom g))) :
    g ⋄ f = X.bundled.one x := by
  rw [← inducedFunctor_over, ← inducedFunctor_over, over_mutuallyInverse] at h
  exact (hp.ff _ _).injective h

private lemma mapClass_line (p : X ⟶ Y) {x y : X.bundled} {x' y' : Y.bundled}
    (f : X.bundled.cohomology x y)
    (hx : p.obj x = x') (hy : p.obj y = y') :
    mapClass p (.ofHom f) = .ofHom (BarGluing.mapAt p hx hy f) := by
  cases hx; cases hy; rfl

lemma mutuallyInverse_loop {f : X ⟶ Z} {g : Y ⟶ Z} {x x' : X.bundled} {y y' : Y.bundled}
    {u : X.bundled.cohomology x x'} {v : Y.bundled.cohomology y y'} {w}
    (h : BarGluing.CompMapsToId f u g v w) :
    MutuallyInverse (mapClass f (.ofHom u)) (mapClass g (.ofHom v)) := by
  obtain ⟨_, a, b, c, d, h⟩ := h
  exact ⟨_, _, _, _, mapClass_line f u a b, mapClass_line g v c d, h⟩

end

variable {C : Type*} [SubstitutionSystem C]

abbrev NullaryOperation (x : Contexts C) := Contexts.nil.env ⟶ x.env

abbrev ProductOperation (x : Contexts C) := (x++x).env ⟶ x.env

namespace ProductOperation
variable {x : Contexts C} (m : ProductOperation x)

def join (a b : NullaryOperation x) : NullaryOperation x := Contexts.tensorMap a b ≫ m

def left (a : NullaryOperation x) : x.env ⟶ x.env := Contexts.tensorMap a (𝟙 x.env) ≫ m

def right (a : NullaryOperation x) : x.env ⟶ x.env := Contexts.tensorMap (𝟙 x.env) a ≫ m

end ProductOperation

variable {x : Contexts C} (F : SplitDiagram (TermContext C) DG.DGCat) (u : NullaryOperation x)
  (m : ProductOperation x)

/-- Endpoints of a degree-zero line. -/
def HasSpecifiedEnds (p q : NullaryOperation x) (l : CohomologyArrow (F.obj x.ctx)) : Prop :=
  l.src = F.nullaryValue p ∧ l.tgt = F.nullaryValue q ∧ Morita.Homogeneous 0 l.val

def AdjointPair (a b : NullaryOperation x) : Prop :=
  ∃ l r, HasSpecifiedEnds F u (m.join a b) l ∧ HasSpecifiedEnds F (m.join b a) u r ∧
    MutuallyInverse (mapClass (F.act (m.right a)) l) (mapClass (F.act (m.left a)) r) ∧
    MutuallyInverse (mapClass (F.act (m.left b)) l) (mapClass (F.act (m.right b)) r)

variable {F u m} {G : SplitDiagram (TermContext C) DG.DGCat} (k : F ⟶ G) {a b : NullaryOperation x}

lemma HasSpecifiedEnds.map {l : CohomologyArrow (F.obj x.ctx)} (h : HasSpecifiedEnds F a b l) :
    HasSpecifiedEnds G a b (mapClass (k.app x.ctx) l) := by
  have obj (p : NullaryOperation x) : (k.app x.ctx).obj (F.nullaryValue p) = G.nullaryValue p :=
    SplitDiagram.nullaryObject_natural k LiftedAction.isEmpty_nil p.underlying
  rw [← inducedFunctor_over]
  exact ⟨(congrArg _ h.1).trans (obj a),
    (congrArg _ h.2.1).trans (obj b),
    (inducedFunctor (k.app x.ctx)).mapCohomology.map_degree h.2.2⟩

private lemma mapClass_map (f : x.env ⟶ x.env) (l : CohomologyArrow (F.obj x.ctx)) :
    mapClass (G.act f) (mapClass (k.app x.ctx) l) = mapClass (k.app x.ctx)
      (mapClass (F.act f) l) := by
  rw [← mapClass_comp, ← mapClass_comp]
  exact congrArg (fun g => mapClass g l) (k.natural f.active).symm

include k in
lemma AdjointPair.map (h : AdjointPair F u m a b) :
    AdjointPair G u m a b := by
  obtain ⟨_, _, l, r, i, j⟩ := h
  refine ⟨_, _, l.map k, r.map k, ?_, ?_⟩
  · rw [mapClass_map, mapClass_map]; exact i.mapClass_map _
  · rw [mapClass_map, mapClass_map]; exact j.mapClass_map _

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory DG

open OAI.Algebra.BigradedComplex BigradedDG
open Morita.BundledCategory

section

variable {C D : Type*} [SubstitutionSystem C] [SubstitutionSystem D] {p : C → D}
variable {x : C}
variable (r : SubstitutionMap p)

abbrev mapNullary (u : NullaryOperation (atom x)) : NullaryOperation (atom (p x)) :=
  r.activeFunctor.map u

abbrev mapProduct (m : ProductOperation (atom x)) : ProductOperation (atom (p x)) :=
  r.activeFunctor.map m

variable (m : ProductOperation (atom x)) (a b : NullaryOperation (atom x))

lemma productOperation_join : m.join a b = b ≫ m.left a := by
  have h := Contexts.tensorMap_comp (𝟙 Contexts.nil.env) b a (𝟙 (atom x).env)
  rw [Category.id_comp, Category.comp_id, Contexts.nil_tensorMap] at h
  unfold ProductOperation.join ProductOperation.left
  erw [h, Category.assoc]

lemma mapProduct_left :
    (mapProduct r m).left (mapNullary r a) = r.activeFunctor.map (m.left a) := by
  have w :=
    (pullback_prior r (Contexts.tensorSquare a (𝟙 (atom x).env))).unique (Contexts.tensorSquare ..)
  unfold ProductOperation.left
  erw [r.activeFunctor.map_comp, w]

lemma mapProduct_right :
    (mapProduct r m).right (mapNullary r a) = r.activeFunctor.map (m.right a) := by
  have w :=
    (pullback_later r (Contexts.tensorSquare (𝟙 (atom x).env) a)).unique (Contexts.tensorSquare ..)
  unfold ProductOperation.right
  erw [r.activeFunctor.map_comp, w]

lemma mapProduct_join :
    (mapProduct r m).join (mapNullary r a) (mapNullary r b) = mapNullary r (m.join a b) := by
  rw [productOperation_join, productOperation_join, mapProduct_left]
  unfold mapNullary
  rw [r.activeFunctor.map_comp]

lemma bendNullaryOperation_rename (E : SplitDiagram (TermContext D) DG.DGCat)
    (u : NullaryOperation (atom x)) :
    AdjointPair E (mapNullary r u) (mapProduct r m) (mapNullary r a) (mapNullary r b) ↔
      AdjointPair (onPullback r E) u m a b := by
  unfold AdjointPair
  rw [mapProduct_join, mapProduct_join, mapProduct_left, mapProduct_left, mapProduct_right,
      mapProduct_right]
  rfl

end

namespace PairedActions

open DG.Seam DG.WordGrammar

universe u
variable {s : Seam.{u}} {p : s.Node}

abbrev unaryMap (p : s.Node) := atom (ArrowColor.mk p p)

abbrev nullaryOperation (a : NullaryArrow p p) : NullaryOperation (unaryMap p) :=
  s.arrowColorComposition.generator a

abbrev compositionOp (p : s.Node) : ProductOperation (unaryMap p) :=
  contextHom⟦ctx⟦_,_⟧,_ | .compGenerators (.var _ 0) (.var _ 1)⟧

private abbrev l (a : NullaryArrow p p) : (unaryMap p).env ⟶ (unaryMap p ++ unaryMap p).env :=
  contextHom⟦ctx⟦_⟧,_ | .ofGenerator _ a, .var _ 0⟧

private abbrev r (a : NullaryArrow p p) : (unaryMap p).env ⟶ (unaryMap p ++ unaryMap p).env :=
  contextHom⟦ctx⟦_⟧,_ | .var _ 0, .ofGenerator _ a⟧

variable (a b : NullaryArrow p p)

lemma left :
    (compositionOp p).left (nullaryOperation a) = s.arrowColorComposition.left a p := by
  have h : Contexts.TensorSquare (nullaryOperation a) (𝟙 (unaryMap p).env) (l a) := by
    constructor <;> apply WordGrammar.hom_ext <;> intro i <;>
      obtain rfl : i = 0 := Fin.eq_zero i <;>
      cases a <;> funext e <;> cases e <;> rfl
  unfold ProductOperation.left
  erw [(Contexts.tensorSquare ..).unique h]
  apply single_output_ext
  cases a <;> rintro ⟨⟩ <;> rfl

lemma right :
    (compositionOp p).right (nullaryOperation a) = s.arrowColorComposition.right a p := by
  have h : Contexts.TensorSquare (𝟙 (unaryMap p).env) (nullaryOperation a) (r a) := by
    constructor <;> apply WordGrammar.hom_ext <;> intro i <;>
      obtain rfl : i = 0 := Fin.eq_zero i <;>
      cases a <;> funext e <;> cases e <;> rfl
  unfold ProductOperation.right
  erw [(Contexts.tensorSquare ..).unique h]
  apply single_output_ext
  cases a <;> rintro ⟨⟩ <;> rfl

lemma join :
    (compositionOp p).join (nullaryOperation a) (nullaryOperation b) =
      s.arrowColorComposition.composite a b := by
  rw [productOperation_join, PairedActions.left]
  apply single_output_ext
  cases a <;> cases b <;> rintro ⟨⟩ <;> rfl

lemma extract (F : SplitDiagram (TermContext s.ArrowColor) DG.DGCat)
    (z : F.actionOfGenerators.Adj a b) (hz : z.degree = 0) :
    AdjointPair F (nullaryOperation (.unit p)) (compositionOp p) (nullaryOperation a)
      (nullaryOperation b) := by
  unfold AdjointPair
  rw [join, join, PairedActions.left, PairedActions.left, PairedActions.right, PairedActions.right]
  refine ⟨BundledHom.ofHom z.η, BundledHom.ofHom z.ε, ⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩,
    mutuallyInverse_loop z.leftTriangle, mutuallyInverse_loop z.rightTriangle⟩
  · have g := z.grη; rw [hz] at g; exact g
  · have g := z.grε; rw [hz, neg_zero] at g; exact g

end PairedActions

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory DG

open OAI.Algebra.BigradedComplex BigradedDG
open Morita.BundledCategory

variable {C : Type*} [SubstitutionSystem C] {F : SplitDiagram (TermContext C) DG.DGCat}

namespace ContextAction
variable {x : Contexts C} (S : ContextAction C) (m : ProductOperation x) (a : NullaryOperation x)

lemma productOperation_left (l : S.L x) :
    (S.two m).mapBundledHom (.id (S.null a)) l = S.act (m.left a) l := by
  have h := S.unzip (Contexts.tensorSquare a (𝟙 x.env)) S.root l
  have i : S.act (𝟙 _) l = l := S.id _
  rw [i] at h
  rw [two_over, id_null, ← h, ContextAction.step]
  exact congrArg (S.act (m.left a)) (S.left _)

lemma productOperation_right (l : S.L x) :
    (S.two m).mapBundledHom l (.id (S.null a)) = S.act (m.right a) l := by
  have h := S.unzip (Contexts.tensorSquare (𝟙 x.env) a) l S.root
  have i : S.act (𝟙 _) l = l := S.id _
  rw [i] at h
  rw [two_over, id_null, ← h, ContextAction.step]
  exact congrArg (S.act (m.right a)) (S.right _)

lemma productOperation_join (b : NullaryOperation x) :
    S.two m (S.null a) (S.null b) = S.null (m.join a b) := by
  suffices (.id (S.two m (S.null a) (S.null b)) : S.L x) = .id (S.null (m.join a b)) from
    congrArg BundledHom.src this
  rw [← Binary.mapBundledHom_id, two_over, id_null, id_null, id_null,
    ← S.unzip (Contexts.tensorSquare a b), ContextAction.step]
  exact congrArg (S.act (m.join a b)) (S.left _)

end ContextAction

private lemma find_line {A B : DG.DGCat} (p : A ⟶ B) (hp : FullyFaithful p)
    (x y : A.bundled) (l : CohomologyArrow B)
    (x₀ : l.src = p.obj x) (y₀ : l.tgt = p.obj y) (g : Morita.Homogeneous 0 l.val) :
    ∃ f : A.bundled.cohomology x y, Morita.Homogeneous 0 f ∧ mapClass p (.ofHom f) = l := by
  rcases l with ⟨_, _, z⟩
  cases x₀; cases y₀
  obtain ⟨f, e⟩ : ∃ f, (inducedFunctor p).mapCohomology f = z := (hp.ff x y).surjective z
  cases e
  refine ⟨f, ?_, (inducedFunctor_over ..).symm⟩
  rw [← (inducedFunctor p).mapCohomology.inv_apply (hp.ff x y) f]
  exact ((inducedFunctor p).mapCohomology.inv _).map_degree g

variable {d : SplitSeam.{0}} {c : d.Slot → C} (r : SubstitutionMap c) (i : d.Node)

abbrev seamUnit : NullaryOperation (atom (c (.arrow i i))) :=
  r.activeFunctor.map (SplitSeam.entry i)

abbrev compositionOp : ProductOperation (atom (c (.arrow i i))) :=
  r.activeFunctor.map (SplitSeam.composeArrows i i i)

private lemma enrich_duality {P : Type} {i : P} (T : Composition P) {U : DG.DGCat}
    (d : (T.hom i i).dgCategory ⟶ U) (h : FullyFaithful d) {a b : T.hom i i}
    (cup : (T.hom i i).cohomology (T.unit i) (T.compose a b)) (cap : (T.hom i i).cohomology
        (T.compose b a) (T.unit i))
    (g : Morita.Homogeneous 0 cup) (g' : Morita.Homogeneous 0 cap)
    (e : MutuallyInverse (mapClass d (T.compose.mapBundledHom (.ofHom cup) (.id a)))
      (mapClass d (T.compose.mapBundledHom (.id a) (.ofHom cap))))
    (f : MutuallyInverse (mapClass d (T.compose.mapBundledHom (.id b) (.ofHom cup)))
      (mapClass d (T.compose.mapBundledHom (.ofHom cap) (.id b)))) :
    Nonempty (T.Duality a b) := by
  refine ⟨cup, cap, g, g', ?_, ?_⟩
  · apply pair_mapClass h
    exact e
  · apply pair_mapClass h
    exact f

namespace LiftedAction
variable (Z : LiftedAction F)

local notation "T" => Z.contextAction.composition r
local notation "A" => Composition.hom T i i
local notation "X" => atom (c (SplitSeam.Slot.arrow i i))
local notation "m" => compositionOp r i

def nullaryObj (a : NullaryOperation X) : A :=
  (T).relabeling.key.symm (Z.contextAction.null a)

private abbrev underlyingMap : (A).dgCategory ⟶ F.obj (X).ctx :=
  (T).relabeling.forget ≫ Z.inc X

private lemma fullyFaithful_readArrow : FullyFaithful (Z.underlyingMap r i) :=
  FullyFaithful.comp (fun _ _ => CochainMap.quasiIso_id _) (Z.fullyFaithful _)

private lemma mapClass_read (l : BundledHom A) :
    mapClass (Z.underlyingMap r i) l = Z.includeClass ((T).relabeling.forgetClass l) := by
  have e : mapClass (T).relabeling.forget l = (T).relabeling.forgetClass l :=
    (inducedFunctor_over ..).symm.trans ((T).relabeling.forgetOnHomology_over l)
  unfold underlyingMap
  rw [mapClass_comp, e]
  rfl

lemma key_nullaryObj (a : NullaryOperation X) :
    (T).relabeling.key (Z.nullaryObj r i a) = Z.contextAction.null a :=
  Equiv.apply_symm_apply ..

lemma nullaryObj_realizesBinary (a : NullaryOperation X) :
    (Z.inc X).obj ((T).relabeling.key (Z.nullaryObj r i a)) = F.nullaryValue a := by
  rw [key_nullaryObj]
  exact Z.eval_null a _

private lemma read_unit :
    (Z.underlyingMap r i).obj ((T).unit i) = F.nullaryValue (seamUnit r i) := by
  change (Z.inc X).obj ((T).relabeling.key _) = _
  rw [(T).key_unit]
  exact Z.eval_null (seamUnit r i) _

private lemma read_compose (a b : NullaryOperation X) :
    (Z.underlyingMap r i).obj ((T).compose (Z.nullaryObj r i a) (Z.nullaryObj r i b)) =
      F.nullaryValue ((m).join a b) := by
  change (Z.inc X).obj ((T).relabeling.key _) = _
  rw [(T).key_compose, key_nullaryObj, key_nullaryObj]
  change (Z.inc X).obj (Z.contextAction.two m _ _) = _
  rw [Z.contextAction.productOperation_join]
  exact Z.eval_null ((m).join a b) _

private lemma read_left (a : NullaryOperation X) (l : BundledHom A) :
    mapClass (Z.underlyingMap r i) ((T).compose.mapBundledHom (.id (Z.nullaryObj r i a)) l) =
      mapClass (F.act ((m).left a)) (mapClass (Z.underlyingMap r i) l) := by
  rw [mapClass_read, mapClass_read, (T).low_compose, Relabeling.low_id, key_nullaryObj]
  change Z.includeClass (x := X) ((Z.contextAction.two m).mapBundledHom _ _) = _
  rw [Z.contextAction.productOperation_left, Z.includeClass_act]
  rfl

private lemma read_right (a : NullaryOperation X) (l : BundledHom A) :
    mapClass (Z.underlyingMap r i) ((T).compose.mapBundledHom l (.id (Z.nullaryObj r i a))) =
      mapClass (F.act ((m).right a)) (mapClass (Z.underlyingMap r i) l) := by
  rw [mapClass_read, mapClass_read, (T).low_compose, Relabeling.low_id, key_nullaryObj]
  change Z.includeClass (x := X) ((Z.contextAction.two m).mapBundledHom _ _) = _
  rw [Z.contextAction.productOperation_right, Z.includeClass_act]
  rfl

lemma nullaryOperation_duality (a b : NullaryOperation X) (h : AdjointPair F (seamUnit r i) m a b) :
    Nonempty ((T).Duality (Z.nullaryObj r i a) (Z.nullaryObj r i b)) := by
  obtain ⟨l, v, x, y, e, f⟩ := h
  obtain ⟨cup, hcup, rfl⟩ := find_line _ (Z.fullyFaithful_readArrow r i) _ _ l
    (x.1.trans (Z.read_unit r i).symm)
    (x.2.1.trans (Z.read_compose r i a b).symm)
    x.2.2
  obtain ⟨cap, hcap, rfl⟩ := find_line _ (Z.fullyFaithful_readArrow r i) _ _ v
    (y.1.trans (Z.read_compose r i b a).symm)
    (y.2.1.trans (Z.read_unit r i).symm)
    y.2.2
  rw [← read_left, ← read_right] at e f
  exact enrich_duality T _ (Z.fullyFaithful_readArrow r i) cup cap hcup hcap e f

end LiftedAction

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence
