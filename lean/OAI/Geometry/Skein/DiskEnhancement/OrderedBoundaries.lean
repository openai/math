import OAI.Geometry.Skein.CouponArray.LocalEquivalences
import OAI.Geometry.Skein.CouponArray.TracedAlgebras
import OAI.Geometry.Skein.DiskEnhancement.GeometricComparison

/-!
The graded comparison on ordered boundary configurations realizes the ordinary tangle action.
-/

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open SignedDisk TangleCategory Skein

lemma extend_family {I J : Type*} {P : J → Sort*} (f : I → J)
    (h : Function.Bijective f) (x : ∀ i, P (f i)) :
    ∃ y : ∀ j, P j, ∀ i, y (f i) = x i := by
  choose g u using h.surjective
  refine ⟨fun j => (u j) ▸ x (g j), ?_⟩
  intro i
  suffices ∀ j (v : f j = f i), (v ▸ x j : P (f i)) = x i from this _ _
  intro j v
  obtain rfl := h.injective v
  rfl

variable [HasMovieOperations] {K : BallOperations} {k : CylinderModels K} {F : FilmComposition K}
  {P : Placements K}
variable {S : Sector} {V : TangleAction K P.toTangleOperations S}
variable (c : BareComparison k F P) (M : TangleComparison F P V)
variable {p q r s i j : OrderedConfig}

lemma read_homogeneous {s : Site} {a b : s.obj}
    {g} {x : TangleCategory.Hom K a b} (hx : Homogeneous g x) : Morita.Homogeneous g
      (c.read x) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨w, rfl, rfl⟩ := hx
      exact c.gr w
  | zero => rw [map_zero]; exact Morita.Homogeneous.zero
  | add _ _ _ _ a b => rw [map_add]; exact a.add b
  | smul z _ _ a => rw [map_smul]; exact a.smul z

abbrev keyCell (C : CylinderAlgebra .bare) (p q : OrderedConfig) :=
  fiber C p.config q.config

abbrev orderedTangle (p q : OrderedConfig) := DiskEnhancement.Tangle p.config q.config

abbrev toLabel {p q : OrderedConfig} (a : DiskTangle p q) : orderedTangle p q := castAct a

omit [HasMovieOperations] in
lemma toLabel_bij (p q : OrderedConfig) :
    Function.Bijective (toLabel (p := p) (q := q)) := cast_bij (BoundarySite p q)

abbrev modelCell (S : Sector) (p q : OrderedConfig) :=
  (S.field p q).underlying.indexed

abbrev modelObject {T : TangleOperations} (V : TangleAction K T S) (p q : OrderedConfig)
    (a : orderedTangle p q) :
    S.field p q :=
  V.obj (p := p) (q := q) a.tangle

private abbrev CompareHom (k : CylinderModels K) {T : TangleOperations} (V : TangleAction K T S)
    (a b : orderedTangle p q) :=
  Morita.CohomologyMap ((keyCell (k.obj .bare) p q).dg.homComplex a b)
    ((modelCell S p q).dg.homComplex (modelObject V p q a) (modelObject V p q b))

private lemma exists_on (a b : DiskTangle p q) :
    ∃ f : CompareHom k V (toLabel a) (toLabel b), ∀ x, f (c.read x) = M.equiv x := by
  let g := (c.read (x := a) (y := b)).symm.trans (M.equiv (a := a) (b := b))
  let u : Morita.CohomologyMap ((S.field p q).homComplex (V.obj a) (V.obj b))
      ((keyCell (k.obj .bare) p q).dg.homComplex (toLabel a) (toLabel b)) :=
    ⟨g.symm.toLinearMap, by
      intro d x hx
      obtain ⟨t, rfl⟩ := (M.equiv (a := a) (b := b)).surjective x
      change Morita.Homogeneous d (c.read (M.equiv.symm (M.equiv t)))
      rw [LinearEquiv.symm_apply_apply]
      exact read_homogeneous c (s := BoundarySite p q) ((M.graded d t).mpr hx)⟩
  have hu : Function.Bijective u := g.symm.bijective
  refine ⟨u.inv hu, ?_⟩
  intro x
  apply hu.injective
  refine (u.apply_inv hu (c.read x)).trans ?_
  exact congrArg c.read (M.equiv.symm_apply_apply x).symm

private lemma exists_compareHom (p q : OrderedConfig) :
    ∃ f : (a b : orderedTangle p q) → CompareHom k V a b,
      ∀ {a b : DiskTangle p q} (x : TangleCategory.Hom K a b),
        f (toLabel a) (toLabel b) (c.read x) = M.equiv x := by
  choose g hg using exists_on c M (p := p) (q := q)
  obtain ⟨f, hf⟩ := extend_family
    (P := fun x : orderedTangle p q × orderedTangle p q => CompareHom k V x.1 x.2)
    (Prod.map toLabel toLabel) ((toLabel_bij p q).prodMap (toLabel_bij p q))
    (fun i => g i.1 i.2)
  refine ⟨fun a b => f (a, b), ?_⟩
  intro a b x
  have t : f (toLabel a, toLabel b) = g a b := hf (a, b)
  exact (congrArg (fun e => e (c.read x)) t).trans (hg ..)

private def compareHom (a b : orderedTangle p q) : CompareHom k V a b :=
  (exists_compareHom c M p q).choose a b

private lemma compareHom_read {a b : DiskTangle p q} (x : TangleCategory.Hom K a b) :
    compareHom c M (toLabel a) (toLabel b) (c.read x) = M.equiv x :=
  (exists_compareHom c M p q).choose_spec x

def comparison (p q : OrderedConfig) :
    keyCell (k.obj .bare) p q ⟶ (modelCell S p q).cohomologyObj where
  obj := modelObject V p q
  map {a b} := compareHom c M a b
  map_one a := by
    obtain ⟨a, rfl⟩ := (toLabel_bij p q).surjective a
    exact (congrArg (compareHom c M (toLabel a) (toLabel a)) (c.id a).symm).trans
      ((compareHom_read c M (F.id a)).trans (M.one a))

  map_mul {a b d} y x := by
    obtain ⟨a, rfl⟩ := (toLabel_bij p q).surjective a
    obtain ⟨b, rfl⟩ := (toLabel_bij p q).surjective b
    obtain ⟨d, rfl⟩ := (toLabel_bij p q).surjective d
    obtain ⟨x, rfl⟩ := (c.read (x := a) (y := b)).surjective x
    obtain ⟨y, rfl⟩ := (c.read (x := b) (y := d)).surjective y
    symm
    refine (congrArg₂ (fun y x => (S.field p q).underlying.mul (i := V.obj a) (j := V.obj b)
      (k := V.obj d) y x) (compareHom_read c M y) (compareHom_read c M x)).trans ?_
    symm
    exact (congrArg (compareHom c M (toLabel a) (toLabel d)) (c.comp y x).symm).trans
      ((compareHom_read c M (F.comp y x)).trans (M.comp y x))

lemma comparison_read {a b : DiskTangle p q} (x : TangleCategory.Hom K a b) :
    (comparison c M p q).map (i := toLabel a) (j := toLabel b) (c.read x) = M.equiv x :=
  compareHom_read c M x

lemma comparison_ff (p q : OrderedConfig) :
    CohomologyCat.QuasiFullyFaithful (comparison c M p q) := by
  intro a b
  obtain ⟨a, rfl⟩ := (toLabel_bij p q).surjective a
  obtain ⟨b, rfl⟩ := (toLabel_bij p q).surjective b
  rw [← Function.Bijective.of_comp_iff _ (c.read (x := a) (y := b)).bijective]
  exact Eq.mpr (congrArg Function.Bijective
    (funext (comparison_read c M (a := a) (b := b)))) M.equiv.bijective

abbrev ordinaryOperation (C : CylinderAlgebra .bare) {T : TangleOperations} {J : Juxtaposition T}
    (m : Composition J p q r s i j) :
    keyCell C p q ⊗ keyCell C r s ⟶ keyCell C i j :=
  C.binary (ordinaryBinary m.actual)

lemma ordinaryOperation_read {J : Juxtaposition P.toTangleOperations}
    (m : Composition J p q r s i j)
    {a b : DiskTangle p q} {d e : DiskTangle r s} (x : TangleCategory.Hom K a b)
      (y : TangleCategory.Hom K d e) :
    (ordinaryOperation (k.obj .bare) m).map (CohomologyCat.both
        (X := keyCell (k.obj .bare) p q) (i := toLabel a) (j := toLabel b)
        (Y := keyCell (k.obj .bare) r s) (k := toLabel d) (l := toLabel e)
        (c.read x) (c.read y)) =
      c.read (P.two m.actual x y) :=
  ((k.obj .bare).binary_pair (ordinaryBinary m.actual)
    (x := castAct a) (x' := castAct b) (y := castAct d) (y' := castAct e)
    (c.read x) (c.read y)).trans (c.binary m.actual x y).symm

abbrev modelOperation {T : TangleOperations} {J : Juxtaposition T}
    (S : Sector) (m : Composition J p q r s i j) :
    modelCell S p q ⊗ modelCell S r s ⟶ modelCell S i j :=
  (Morita.toQuasiFunctor (m.functor S)).markedMap

abbrev comparisonTag {T : TangleOperations} (V : TangleAction K T S)
    (m : Composition V.juxtaposition p q r s i j)
    (x : orderedTangle p q) (y : orderedTangle r s) :
    ArrowUnit (modelCell S i j).dg :=
  ArrowUnit.ofIso (V.chainIso m x.tangle y.tangle)

omit [HasMovieOperations] in
lemma layout_square (m : Composition V.juxtaposition p q r s i j)
    {a b : DiskTangle p q} {d e : DiskTangle r s} (x : V.h a b) (y : V.h d e) :
    Morita.CohomologyIso.Square (V.chainIso m a d) (V.chainIso m b e)
      ((modelOperation S m).map (MarkedDG.pair (X := modelCell S p q) (Y := modelCell S r s) x y))
      (V.act m x y) := by
  refine CohomologyCat.square_rewrite (a' := Morita.BundledCategory.StrictFunctor.mapCohomology₂
      (m.functor S) x y) ?_ rfl ?_
  · let z := MarkedDG.pair (X := modelCell S p q) (Y := modelCell S r s) x y
    exact (MarkedDG.marked_map (Morita.toQuasiFunctor (m.functor S)) z).trans
      (Morita.toQuasiFunctor_cohomology (m.functor S) _ _ z)
  · unfold Morita.CohomologyIso.Square TangleAction.act
    rw [Morita.cohomComp_assoc, Morita.cohomComp_assoc, (V.chainIso m a d).inverse_laws.2,
        Morita.cohomComp_id]

omit [HasMovieOperations] in
private lemma box_calc {X Y U V W : CohomologyCat} (l : X ⟶ U) (r : Y ⟶ V)
    (p : U ⊗ V ⟶ W) {i j k t} (x : X.dg.cohomHom i j) (y : Y.dg.cohomHom k t)
    {a b} (h : l.map x = a) (g : r.map y = b) :
    ((l ⊗ₘ r) ≫ p).map (CohomologyCat.both x y) = p.map (CohomologyCat.both a b) := by
  rw [CohomologyCat.comp_map, CohomologyCat.tensorHom_both, h, g]; rfl

omit [HasMovieOperations] in
private lemma orderedComposition_calc {X Y Z : CohomologyCat} (l : X ⟶ Y) (r : Y ⟶ Z)
    {i j} (x : X.dg.cohomHom i j) {a b} (h : l.map x = a) (g : r.map a = b) :
    (l ≫ r).map x = b := by rw [CohomologyCat.comp_map,h,g]

lemma comparison_via (m : Composition V.juxtaposition p q r s i j) :
    CohomologyCat.Comparison
      ((comparison c M p q ⊗ₘ comparison c M r s) ≫ (modelOperation S m).cohomology)
      (ordinaryOperation (k.obj .bare) m ≫ comparison c M i j)
      (fun x => comparisonTag V m x.1 x.2) := by
  unfold comparisonTag
  apply CohomologyCat.comparison_tensor₂
  intro a b d e x y
  obtain ⟨a, rfl⟩ := (toLabel_bij p q).surjective a
  obtain ⟨b, rfl⟩ := (toLabel_bij p q).surjective b
  obtain ⟨d, rfl⟩ := (toLabel_bij r s).surjective d
  obtain ⟨e, rfl⟩ := (toLabel_bij r s).surjective e
  obtain ⟨x, rfl⟩ := (c.read (x := a) (y := b)).surjective x
  obtain ⟨y, rfl⟩ := (c.read (x := d) (y := e)).surjective y

  refine CohomologyCat.square_rewrite ?_ ?_ (layout_square m (M.equiv x) (M.equiv y))
  · exact box_calc (comparison c M p q) (comparison c M r s) (modelOperation S m).cohomology
      (i := toLabel a) (j := toLabel b) (k := toLabel d) (t := toLabel e) (c.read x) (c.read y)
      (comparison_read c M x) (comparison_read c M y)
  · exact orderedComposition_calc _ _ _ (ordinaryOperation_read c m x y)
      ((comparison_read c M (P.two m.actual x y)).trans (M.act m x y))

open DGModel

abbrev OrderedModels (C : CylinderAlgebra .bare) :=
  (p q : OrderedConfig) → DGModel (keyCell C p q)

structure GradedComparison (B : OrderedModels (k.obj .bare)) where
  compareCell (p q : OrderedConfig) : (B p q).cat ⟶ modelCell S p q
  «over» (p q : OrderedConfig) : DGModel.Over (B p q) (canonical _) (compareCell p q) (comparison c M p q)

namespace GradedComparison

lemma exists_gradedComparison :
    ∃ B : OrderedModels (k.obj .bare), Nonempty (GradedComparison c M B) := by
  choose B f e using fun p q => DGModel.pull (canonical _) (comparison_ff c M p q)
  exact ⟨B, ⟨⟨f, e⟩⟩⟩

variable {c M} {B : OrderedModels (k.obj .bare)} (Q : GradedComparison c M B)

lemma ff (p q : OrderedConfig) : MarkedDG.QuasiFullyFaithful (Q.compareCell p q) :=
  (Q.over p q).ff (comparison_ff c M p q)

variable (m : Composition V.juxtaposition p q r s i j)

structure Correct (f : (B p q).cat ⊗ (B r s).cat ⟶ (B i j).cat) : Prop where
  «over» : DGModel.Over ((B p q).box (B r s)) (B i j) f (ordinaryOperation (k.obj .bare) m)
  via : MarkedDG.Comparison ((Q.compareCell p q ⊗ₘ Q.compareCell r s) ≫ modelOperation S m)
    (f ≫ Q.compareCell i j) (fun x => comparisonTag V m x.1 x.2)

omit [HasMovieOperations] in
private lemma over_nat₂ {X Y Z : MarkedDG} (f : X ⊗ Y ⟶ Z) :
    DGModel.Over ((canonical X.cohomologyObj).box (canonical Y.cohomologyObj))
      (canonical Z.cohomologyObj) f f.cohomology := by
  change f.cohomology ≫ 𝟙 _ = (𝟙 X.cohomologyObj ⊗ₘ 𝟙 Y.cohomologyObj) ≫ f.cohomology
  rw [id_tensorHom_id, comp_id, id_comp]

omit [HasMovieOperations] in
private lemma via_nat {X Y : MarkedDG} {f g : X ⟶ Y} {t} :
    LiftsComparison (canonical Y.cohomologyObj) f g t ↔ MarkedDG.Comparison f g t := by
  change MarkedDG.Comparison f g (fun i => CohomologyCat.Hom.arrowUnit (𝟙 Y.cohomologyObj) (t i)) ↔
    _
  exact ⟨fun v => v.congr (fun _ => CohomologyCat.id_arrowUnit _),
    fun v => v.congr (fun _ => (CohomologyCat.id_arrowUnit _).symm)⟩

lemma exists_correct : ∃ f, Q.Correct m f := by
  have «over» := ((Q.over p q).tensor (Q.over r s)).comp (over_nat₂ (modelOperation S m))
  obtain ⟨g, g', v⟩ := over.slide (comparison_via c M m)
  obtain ⟨f, f', e⟩ := (Q.over i j).post_lift (comparison_ff c M i j) g'
  exact ⟨f, f', by rw [e]; exact via_nat.mp v⟩

def act := (Q.exists_correct m).choose

lemma correct : Q.Correct m (Q.act m) := (Q.exists_correct m).choose_spec

variable {D : OrderedModels (k.obj .bare)}
variable (u : ∀ p q, (D p q).cat ⟶ (B p q).cat)
variable (h : ∀ p q, DGModel.Over (D p q) (B p q) (u p q) (𝟙 _))

def pull (h : ∀ p q, DGModel.Over (D p q) (B p q) (u p q) (𝟙 _)) : GradedComparison c M D where
  compareCell p q := u p q ≫ Q.compareCell p q
  «over» p q := by
    have a := (h p q).comp (Q.over p q)
    rwa [id_comp] at a

lemma pull_act :
    (Q.pull u h).act m ≫ u i j = (u p q ⊗ₘ u r s) ≫ Q.act m := by
  let R := Q.pull u h
  have o := ((h p q).tensor (h r s)).comp (Q.correct m).over
  have e := (R.correct m).over.comp (h i j)
  rw [id_tensorHom_id, id_comp] at o
  rw [comp_id] at e
  apply (Q.over i j).post_cancel (comparison_ff c M i j) e o
  rw [Category.assoc, Category.assoc]
  have v := (Q.correct m).via.pre (u p q ⊗ₘ u r s)
  rw [← Category.assoc, tensorHom_comp_tensorHom] at v
  exact (R.correct m).via.eq (v.congr (fun x => by
    rw [MarkedDG.tensor_obj, (h p q).obj, (h r s).obj]
    rfl))

abbrev View (B : OrderedModels (k.obj .bare)) (p q : OrderedConfig) :=
  ComparisonModel (C := k.obj .bare) (BoundarySite p q) (B p q)

private lemma exists_read (L : View B p q) :
    ∃ a : Morita.QuasiFunctor L.dg (S.field p q).underlying V.obj, a.markedMap = L.j ≫
      Q.compareCell p q :=
  representative (L.j ≫ Q.compareCell p q) (V.obj (p := p) (q := q)) (by rw [MarkedDG.comp_obj, L.obj, (Q.over ..).obj]; rfl)

def read (L : View B p q) : Morita.QuasiFunctor L.dg (S.field p q).underlying V.obj :=
  (Q.exists_read L).choose

lemma read_named (L : View B p q) :
    (Q.read L).markedMap = L.j ≫ Q.compareCell p q :=
  (Q.exists_read L).choose_spec

lemma read_ff (L : View B p q) : (Q.read L).FullyFaithful := by
  rw [← MarkedDG.qff_marked, Q.read_named]
  exact (MarkedDG.qff_of_iso _).comp (Q.ff p q)

lemma read_mat (L : View B p q) :
    (Q.read L).markedMap.cohomology = L.cohomologyComparison.comparisonMap ≫
      comparison c M p q := by
  rw [Q.read_named]
  have t := L.over.comp (Q.over p q)
  change _ ≫ 𝟙 _ = 𝟙 _ ≫ _ at t
  rwa [comp_id, id_comp] at t

lemma read_image (L : View B p q) {a b : DiskTangle p q} (x : TangleCategory.Hom K a b) :
    (Q.read L).mapCohomology ((L.cohomologyComparison.image c).get x) = M.equiv x := by
  rw [← MarkedDG.marked_map]
  apply ArrowMonoid.tag_inj
  refine (congrArg (fun g => ArrowMonoid.tag (g.map ((L.cohomologyComparison.image c).get x)))
      (Q.read_mat L)).trans ?_
  exact congrArg ArrowMonoid.tag (orderedComposition_calc L.cohomologyComparison.comparisonMap
      (comparison c M p q) _
    (L.cohomologyComparison.read_image c x) (comparison_read c M x))

omit [HasMovieOperations] in
private lemma obtain_via {I J : Type} {A : Morita.IndexedCategory I} {D : Morita.IndexedCategory J}
    {f g : I → J}
    (F : Morita.QuasiFunctor A D f) (G : Morita.QuasiFunctor A D g) (p : ∀ i,
        Morita.CohomologyIso D (f i) (g i))
    (v : MarkedDG.Comparison F.markedMap G.markedMap (fun i => ArrowUnit.ofIso (p i))) :
    Nonempty (F.Comparison G (fun i => (p i).val)) := by
  obtain ⟨q, h, w⟩ := MarkedDG.comparison_marked.mp v
  obtain rfl : q = p := funext (fun i => ArrowUnit.ofIso_inj (h i))
  exact w

def read_via (L : View B p q) (R : View B r s) (T : View B i j)
    (f : DuoArrow L.dg R.dg T.dg m.actual)
    (e : f.markedMap ≫ T.j = (L.j ⊗ₘ R.j) ≫ Q.act m) :
    (((Q.read L).tensor (Q.read R)).compose (Morita.toQuasiFunctor (m.functor S))).Comparison
      (Morita.QuasiFunctor.compose f (Q.read T))
      (fun u => (V.chainIso m u.1 u.2).val) := by
  apply Classical.choice
  apply obtain_via
  rw [MarkedDG.marked_comp, MarkedDG.marked_box, MarkedDG.marked_comp,
    Q.read_named, Q.read_named, Q.read_named, ← tensorHom_comp_tensorHom,
    Category.assoc, ← Category.assoc f.markedMap, e, Category.assoc]
  refine ((Q.correct m).via.pre (L.j ⊗ₘ R.j)).congr ?_
  intro u
  rw [MarkedDG.tensor_obj, L.obj, R.obj]
  rfl

end GradedComparison

variable [IntervalOperations]

def orderedSystem (C : CylinderAlgebra .bare) : CompositionSystem OrderedConfig :=
  (point C).along OrderedConfig.config

def orderedUnits (C : CylinderAlgebra .bare) : (orderedSystem C).UnitConstraints :=
  (pointUnits C).along OrderedConfig.config

def GradedComparison.lift {B : OrderedModels (k.obj .bare)} (Q : GradedComparison c M B)
    (h : StackingAgrees (k.obj .bare) P.toTangleOperations) :
    (orderedSystem (k.obj .bare)).Lift where
  cell := B
  mul p q r := Q.act (.stack p q r)
  mul_over p q r := by
    change DGModel.Over _ _ _ (compose _ _ _ _ _)
    rw [h]
    exact (Q.correct _).over

structure OrderedEnhancement (B : (orderedSystem (k.obj .bare)).Lift) where
  gradedComparison : GradedComparison c M B.cell
  x (p q r : OrderedConfig) : B.mul p q r = gradedComparison.act (.stack p q r)

lemma exists_orderedEnhancement (h : StackingAgrees (k.obj .bare) P.toTangleOperations) :
    ∃ B, Nonempty (OrderedEnhancement c M B) := by
  obtain ⟨_, ⟨Q⟩⟩ := GradedComparison.exists_gradedComparison c M
  exact ⟨GradedComparison.lift c M Q h, ⟨⟨Q, fun _ _ _ => rfl⟩⟩⟩

variable {c M}

namespace OrderedEnhancement

variable {A B : (orderedSystem (k.obj .bare)).Lift}

def pull (b : OrderedEnhancement c M B) (u : A.Map B (orderedSystem _).identity) :
    OrderedEnhancement c M A where
  gradedComparison := b.gradedComparison.pull u.cell u.over
  x p q r := by
    have iso : IsIso (u.cell p r) :=
      DGModel.Over.iso (φ := 𝟙 _) (u.over p r)
    rw [← cancel_mono (u.cell p r), u.mul, b.gradedComparison.pull_act, b.x]
    rfl

end OrderedEnhancement

variable {A : (point (k.obj .bare)).Lift}

/-- Deck attached to an aligned point-lift. -/
def ordinaryComparison (r : RealizesOrdinary A P.toTangleOperations)
    (b : OrderedEnhancement c M (A.along OrderedConfig.config)) :
    WebComparison M where
  base := r.base c
  read p q := b.gradedComparison.read (p := p) (q := q) (r.comparisonModel p.config q.config)
  on_history := b.gradedComparison.read_image _
  vertical p q t :=
    b.gradedComparison.read_via (.stack p q t) (r.comparisonModel p.config q.config)
      (r.comparisonModel q.config t.config) (r.comparisonModel p.config t.config)
      (r.stack p.config q.config t.config)
      (by rw [← b.x]; exact r.named_sq ..)

end

end OAI.Geometry.Skein.DiskEnhancement

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open SpatialAlgebra CouponArray

variable [IntervalOperations]

abbrev stackGenerator : TestBars := fun g => StackGenerator _ _ g

variable {v : ArrayAction} {C : CylinderAlgebra .bare} {o : PrismExtension C}
variable {X Y : TracedAlgebra v o} {A : (point C).Lift} {j : StackLayout v}

lemma nod_fits (j : StackLayout v) (n : TestIso stackGenerator X Y) :
    j.Fits X.image Y.image n.app :=
  (j.fits_iff ..).mpr (fun _ _ _ _ _ e i h => n.barAction_sq h e i)

lemma VerticalComparison.nod (p : VerticalComparison j A X.trace) :
    Nonempty (TestIso stackGenerator X Y) ↔ Nonempty (VerticalComparison j A Y.trace) := by
  constructor
  · rintro ⟨n⟩
    exact ⟨p.via (nod_fits j n.symm) n.symm.over⟩
  · rintro ⟨q⟩
    obtain ⟨f, h, o, _⟩ := p.compare q
    exact ⟨⟨f, o, fun g e i => (j.fits_iff ..).mp h e i g⟩⟩

/-- Low signature for the rectangular model. -/
structure Model (v : ArrayAction) (o : PrismExtension C) (A : (point C).Lift) (atom : Atom) where
  stackLayout : StackLayout v
  stackIsGeometric : RealizesStack stackLayout
  chart : TracedAlgebra v o
  recognizable : Recognizable stackGenerator chart
  verticalComparison : VerticalComparison stackLayout A chart.trace
  wide : HorizontallyFullyFaithful chart.image
  strength : LocalEquivalences atom chart.image

variable {atom : Atom} {F : GlobalDiagram .bare} {s : IsLocal F}

lemma Model.aligned (m : Model v o A atom)
    (l : DiskCohomologyMap C F)
    (b : FamilyComparison s Y.image) (e : b.Aligned Y.trace l) :
    Nonempty (TestIso stackGenerator m.chart Y) ↔ Nonempty (StackComparison A s l) :=
  m.verticalComparison.nod.trans (b.pointComparison m.stackIsGeometric e).compare.symm

open SignedDisk TangleCategory Skein

def ReadMoves (s : IsLocal F) {T : TangleOperations} (J : Juxtaposition T)
    (l : DiskCohomologyMap C F) :
    Prop :=
  ∀ ⦃p q r t i j⦄ (m : Composition J p q r t i j),
    (s.pair (ordinaryBinary m.actual)).cohomology ≫ l i.config j.config =
      (l p.config q.config ⊗ₘ l r.config t.config) ≫ ordinaryOperation C m

variable [HasMovieOperations] {K : BallOperations} {k : CylinderModels K}
  {films : FilmComposition K} {P : Placements K}
variable {S : Sector} {V : TangleAction K P.toTangleOperations S}
variable (c : BareComparison k films P) (M : TangleComparison films P V)

structure RigidEnhancement where
  lift : (point (k.obj .bare)).Lift
  associative : lift.Associative
  unital : lift.Unital (pointUnits _)
  rigid : lift.Rigid
  realizesOrdinary : RealizesOrdinary lift P.toTangleOperations
  orderedEnhancement : OrderedEnhancement c M (lift.along OrderedConfig.config)
  moves {F : GlobalDiagram .bare} {s : IsLocal F} {l : DiskCohomologyMap (k.obj .bare) F}
      (h : ReadMoves s V.juxtaposition l)
      (u : StackComparison lift s l)
      {p q r t i j} (m : Composition V.juxtaposition p q r t i j) :
    s.pair (ordinaryBinary m.actual) ≫ u.step i.config j.config =
      (u.step p.config q.config ⊗ₘ u.step r.config t.config) ≫ orderedEnhancement.gradedComparison.act m

variable {c M}

def RigidEnhancement.history (a : RigidEnhancement c M) : WebComparison M :=
  ordinaryComparison a.realizesOrdinary a.orderedEnhancement

end

end OAI.Geometry.Skein.DiskEnhancement
