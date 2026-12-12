import OAI.CategoryTheory.BigradedDG.SectionExtension
import OAI.CategoryTheory.DG.BarGluing.GluedHom
import OAI.CategoryTheory.DG.CupDuality.Representability
import OAI.CategoryTheory.DG.CyclicEquivalence
import OAI.CategoryTheory.DG.PresheafRealization
import OAI.CategoryTheory.DG.SegalKernel.VertexAction
import OAI.CategoryTheory.DG.SmallSlotModel
import OAI.CategoryTheory.DG.SubstitutionDescent
import OAI.Geometry.Skein.CupTransport
import OAI.Geometry.Skein.ReflectedComposition.ArityInduction
import OAI.Geometry.Skein.ReflectedComposition.CupCompatibility

/-!
A comparison on unframed diagrams lifts to a graded pairing on framed diagrams and supplies the
mirror comparison.
-/

namespace OAI.Geometry.Skein.MirrorComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle SpatialAlgebra Cylinder CupDescent
open OAI.CategoryTheory.DG.SplitDiagram
attribute [local instance] DGCat.relativeDK

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

variable {F : GlobalDiagram h}

private lemma carry_segal {X T : FramedDiagram h Y} {f : X ⟶ T} (w : WeakEq f) :
    X.Segal ↔ T.Segal :=
  have e := segalBelow_iff_weakEq w (fun _ => True)
  ⟨fun x => (e.mp (x.below _)).segal, fun y => (e.mpr (y.below _)).segal⟩

theorem exists_comparisonSpan (Y : I → Manifold.Collars.OrientedManifold 2) (s : IsLocal F) :
    ∃ t : ComparisonSpan (framedDiagram Y F), t.CofibrantPresentation := by
  have : Limits.PreservesColimitsOfShape ℕ (tensor DGCat) := sifted_tensor ..
  have e :=
    (IndexedBoundary.deformation h Y).localDescent_ordered
      (IndexedBoundary.keeps_forgetHeights h .spaced Y)
  obtain ⟨E, g, n, b, w⟩ :=
    e.exists_lift (framedDiagram Y F) (DiskDensity.here_evalDiagram s.labelledDiagram.prismLocal)
  let t : ComparisonSpan (framedDiagram Y F) :=
    ⟨_, E, augmentation.app _, g, weakEq_augmentation _, w⟩
  have : (eraseSpacing h Y).EssSurj :=
    ⟨fun x => by obtain ⟨y, rfl⟩ := e.surj x; exact ⟨y, ⟨.refl _⟩⟩⟩
  have sb : t.B.Segal :=
    (carry_segal t.main_we).mpr (s.labelledDiagram.segal.pull (contextProjection Y))
  exact ⟨t, fun x => ((DGCat.trivialFib_iff _).mp (objectwiseTrivialFib_augmentation _ x)).1,
    (e.preservesSlots.segal_pull_iff E).mp ((carry_segal t.forgetMap_we).mp sb), n, b⟩

end

end OAI.Geometry.Skein.MirrorComparison

namespace OAI.Geometry.Skein.MirrorComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle SpatialAlgebra Cylinder CupDescent
open OAI.CategoryTheory.DG.RepLift OAI.CategoryTheory.DG.TotalRepOver

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

section
variable {X Y : TotalRep} {i j k : ℤ}

@[elab_without_expected_type] def shiftMark (i : ℤ) (r : BundledFiberH X) :
    BundledFiberH (TotalRep.shiftQ i X) :=
  ⟨r.at', GrassmannH.shift i r.val⟩

lemma shiftMark_map (h : i = j) (f : X ⟶ Y) (r : BundledFiberH X) :
    BundledFiberH.map (TotalRep.shiftQMap h f) (shiftMark i r) = shiftMark j
      (BundledFiberH.map f r) :=
  BundledFiberH.ext rfl (heq_of_eq (GrassmannH.arrow_shiftQMap_shift h (f.hom.app _) r.val))

private lemma untilt_pt {X : CategoryTheory.BigradedDG.Cochain} (x : Grassmann X) :
    Grassmann.map (QDegree.shiftQZero _).inv (Grassmann.shift 0 x) = x :=
  Grassmann.ext (fun _ => rfl)

private lemma untilt {X : CategoryTheory.BigradedDG.Cochain} (x : GrassmannH X) :
    GrassmannH.arrow (QDegree.shiftQZero _).inv (GrassmannH.shift 0 x) = x := by
  apply (((GrassmannH.represents_rep x).shift 0).map _).unique
  rw [untilt_pt]
  exact GrassmannH.represents_rep x

lemma shiftMark_zero (r : BundledFiberH X) :
    BundledFiberH.map (TotalRep.shiftQZero _).inv (shiftMark 0 r) = r :=
  BundledFiberH.ext rfl (heq_of_eq (untilt r.val))

private lemma on_rock (f : X ⟶ Y) (a : X.base.Obj)
    (x : FiberH X a) (y : FiberH Y (f.base.obj a))
    (h : GrassmannH.arrow (f.hom.app a) x = y) :
    BundledFiberH.map f ⟨a, x⟩ = ⟨_, y⟩ :=
  congrArg _ h

private lemma pair_mk (a : X.base.Obj) (b : Y.base.Obj)
    (x : FiberH X a) (y : FiberH Y b) :
    BundledFiberH.pair (X := X) (Y := Y) ⟨a, x⟩ ⟨b, y⟩ =
      ⟨(a, b), without_expected_type GrassmannH.pair x y⟩ := rfl

lemma shiftMark_pair (h : i+j = k) (r : BundledFiberH X) (s : BundledFiberH Y) :
    BundledFiberH.map (TotalRep.shiftQTensor h _ _).inv (shiftMark k (r.pair s)) =
      (shiftMark i r).pair (shiftMark j s) := by
  obtain ⟨a, x⟩ := r; obtain ⟨b, y⟩ := s
  rw [pair_mk, shiftMark, shiftMark, shiftMark, pair_mk]
  exact on_rock (TotalRep.shiftQTensor h X Y).inv (a, b)
    (without_expected_type GrassmannH.shift k (GrassmannH.pair x y))
    (without_expected_type GrassmannH.pair (GrassmannH.shift i x) (GrassmannH.shift j y))
    (without_expected_type GrassmannH.arrow_shiftQTensor_inv_shift h x y)

end

section
variable {J : Type*} [Category* J] [HasProjections J]
    {B A : SplitDiagram J DGCat} {s : RepLift.Marking B} {P : SplitLift A} {f : B ⟶ A}

def shiftMarking (m : RepLift.MarkedSection s P f) (w : AdditiveWeight J) :
    RepLift.MarkedSection s (P.shift w) f where
  get {x} d l := shiftMark (w.val x) (m.get d l)
  at' d l := m.at' d l
  unit b d l := by
    rw [RepDiagram.shift_unit, BundledFiberH.map_comp, shiftMark_map, shiftMark_zero, m.unit]
  split c d l := by
    rw [RepDiagram.shift_split, BundledFiberH.map_comp, shiftMark_map, m.split, shiftMark_pair]

lemma shiftMarking_wears {m : RepLift.MarkedSection s P f} (r : m.Natural) (w : AdditiveWeight J) :
    (shiftMarking m w).Natural := by
  intro x y g hg d l
  exact (shiftMark_map (w.active hg) _ _).trans (congrArg _ (r hg d l))

lemma shiftMarking_mark {m : RepLift.MarkedSection s P f} {x : J} {d : (B.obj x).Obj} {l : s.accepts d}
    {p : FiberH (P.total.obj x) ((f.app x).obj d)} (e : m.get d l = ⟨_, p⟩) (w : AdditiveWeight J) :
    (shiftMarking m w).value d l = GrassmannH.shift (w.val x) p :=
  eq_of_heq (BundledFiberH.mk.inj (((shiftMarking m w).mk_value d l).trans
        (congrArg (shiftMark (w.val x)) e))).2

lemma shiftedMarking {m : RepLift.MarkedSection s P f} (r : m.Natural) (w : AdditiveWeight J)
    (Q : SplitLift A) (g : B ⟶ A)
    (hq : Q = P.shift w) (hg : g = f) :
    ∃ n : RepLift.MarkedSection s Q g, n.Natural ∧ ∀ x d l
      (p : FiberH (P.total.obj x) ((f.app x).obj d)),
      m.get d l = ⟨_, p⟩ → HEq (n.value d l) (GrassmannH.shift (w.val x) p) := by
  subst hq hg
  exact ⟨shiftMarking m w, shiftMarking_wears r _, fun _ _ _ _ h => heq_of_eq
      (shiftMarking_mark h w)⟩

end

abbrev inducedGrading (w : QuantumGrading h Y) : AdditiveWeight (SpacedBoundaries h Y) where
  val x := w.grading.val ((eraseSpacing h Y).obj x)
  active g := w.grading.active ((eraseSpacingS h Y).active g)
  blank b := w.grading.blank ((eraseSpacingS h Y).blank _ b)
  split c := w.grading.split ((eraseSpacingS h Y).cuts c)

section
variable {J L : Type*} [Category* J] [HasProjections J]
    [Category* L] [HasProjections L] {u : L ⥤ J}

private lemma total_inj {A : SplitDiagram J DGCat}
    {P Q : SplitLift A} (e : P.total = Q.total) : P = Q :=
  eq_of_heq (show HEq (RepDiagram.pack P.total) (RepDiagram.pack Q.total) by rw [e])

private lemma total_shift {A : SplitDiagram J DGCat} (P : SplitLift A) (w : AdditiveWeight J) :
    (P.shift w).total = (w.diagram.zip P.total).directPost TotalRep.shiftQFun :=
  RepDiagram.total_pack _

private lemma pullbackLayer_total {A : UnframedDiagram h Y} (P : SplitLift A) :
    (pullbackLayer P).total = (eraseSpacingS h Y).pullObj P.total :=
  RepDiagram.total_pack _

private lemma inducedGrading_pullbackLayer (w : QuantumGrading h Y) :
    (eraseSpacingS h Y).pullObj w.grading.diagram = (inducedGrading w).diagram := rfl

private lemma zipped {C D D' : Type*} [Category* C] [Category* D] [Category* D']
    [MonoidalCategory C] [SymmetricCategory C] [MonoidalCategory D] [SymmetricCategory D]
    [MonoidalCategory D'] [SymmetricCategory D']
    (s : PreservesCuts u) (P : SplitDiagram J C) (Q : SplitDiagram J D)
    (F : C × D ⥤ D') [F.Braided] :
    s.pullObj ((P.zip Q).directPost F) =
      ((s.pullObj P).zip (s.pullObj Q)).directPost F := rfl

end

/-! ## The unary module comparison -/

open OAI.CategoryTheory.DG.DGModule hiding assoc

private lemma restrictRepresentable {A B C : DGCat} (s : A ⟶ B) (b : B.Obj)
    (f : B ⟶ C) (ff : DGCat.QuasiFullyFaithful f)
    (t : A ⟶ C) (c : C.Obj) (e : s ≫ f = t) (u : f.obj b = c) :
    ∃ g : restrict s (corep b) ⟶ restrict t (corep c), WeakEq g ∧
      ∀ a, g.app a = DGCat.on f u (DGCat.obj_congr e a) := by
  subst e u
  exact ⟨(DGModule.pull s).map (mapRepresentable f b).hom, fun _ => ff _ _, fun _ => rfl⟩

abbrev restrictedRepresentable (o : PointedTarget) := restrict o.arrow (corep o.basepoint)

lemma restrictRepresentable_send {o o' : PointedTarget} (f : PointedTarget.Map o o')
    (ff : DGCat.QuasiFullyFaithful f.tgt) :
    ∃ g : restrictedRepresentable o ⟶ restrict f.src (restrictedRepresentable o'), WeakEq g ∧
      ∀ d u, GrassmannH.arrow (g.app d) u = f.send rfl u := by
  obtain ⟨g, q, h⟩ := restrictRepresentable _ _ _ ff _ _ f.comm f.preservesPoint
  exact ⟨g, q, fun d u => congrArg (fun x => GrassmannH.arrow x u) (h d)⟩

lemma restrictRepresentable_ring {o o' : PointedTarget} {P : DGModule o'.src} {Q : DGModule o'.tgt}
    (f : PointedTarget.Map o o') (ff : DGCat.QuasiFullyFaithful f.tgt)
      (s : RepresentableLift o' P Q) :
    ∃ g : restrictedRepresentable o ⟶ restrict f.src P, WeakEq g ∧
      ∀ d u, GrassmannH.arrow (g.app d) u = s.classEquiv _ (f.send rfl u) := by
  obtain ⟨g, q, h⟩ := restrictRepresentable_send f ff
  exact ⟨g ≫ (DGModule.pull f.src).map s.pullIso.hom, q.comp (WeakEq.iso _), fun d u =>
    (GrassmannH.arrow_comp (g.app d) (s.pullIso.hom.app _) u).trans (congrArg _ (h d u))⟩

lemma exists_restricted_shift_iso {o o' : PointedTarget} {P : DGModule o'.src} {Q : DGModule o'.tgt}
    (f : PointedTarget.Map o o') (ff : DGCat.QuasiFullyFaithful f.tgt)
      (s : RepresentableLift o' P Q)
    {i j : ℤ} (e : i = j) :
    ∃ g : DerivedHom (o.shiftedRepresentable i) ((restrict f.src P).shiftQ j), IsIso g ∧
      ∀ d (u : o.PointedHom d), DerivedHom.mapModuleH g (o.shiftClass i u) =
        GrassmannH.shift j (s.classEquiv _ (f.send rfl u)) := by
  obtain ⟨k, q, h⟩ := restrictRepresentable_ring f ff s
  refine ⟨ho (shiftQMap e k), ((weakEq_shiftQMap_iff e k).mpr q).isIso, fun d u => ?_⟩
  rw [DerivedHom.mapModuleH_ho]
  exact (GrassmannH.arrow_shiftQMap_shift e (k.app d) u).trans (congrArg _ (h d u))

lemma shiftedRepresentation_clear {E : UnframedDiagram h Y} (k : MarkingData E)
    (w : QuantumGrading h Y) :
    (shiftedRepresentation k w).SplitQuasiIso :=
  fun _ _ _ _ _ c => (RepDiagram.quasiIso_shift_split w.grading k.pairedMarking c).mpr
    (k.clear ((ReflectedComposition.doubleToFixedS h Y).cuts c))

variable [CylinderReparam.IntervalOperations] {F : GlobalDiagram h} {r : Mirror F}
  {t : ComparisonSpan (framedDiagram Y F)}
    {e : CupCap.CupSystem r} {k : MarkingData t.E} {w : QuantumGrading h Y}

omit [CylinderReparam.IntervalOperations] in
private lemma flashing {o o' : PointedTarget} {P : DGModule o'.src} {Q : DGModule o'.tgt}
    (f : PointedTarget.Map o o') (ff : DGCat.QuasiFullyFaithful f.tgt)
      (s : RepresentableLift o' P Q)
    {i j : ℤ} (e : i = j) (lit : ∀ d, o.PointedHom d → Prop) {acc : o.src.Obj → Prop}
    {V : DGModule o.src} (h : V = restrict f.src (P.shiftQ j))
    (m : ∀ d, acc d → GrassmannH (V.C d))
    (w : ∀ d l u, lit d u → HEq (m d l) (GrassmannH.shift j (s.classEquiv _ (f.send rfl u)))) :
    Pairing (o.shiftedRepresentable i) (fun d z => ∃ u, lit d u ∧ z = o.shiftClass i u) m := by
  subst h
  obtain ⟨g, h, v⟩ := exists_restricted_shift_iso f ff s e
  exact ⟨g, h, by rintro d l _ ⟨u, h, rfl⟩; exact (v d u).trans (eq_of_heq (w d l u h).symm)⟩

omit [CylinderReparam.IntervalOperations] in
private lemma pulledRepresentation_eq {P : Topology.Prism} (a : MirrorComparison.Color h Y P) :
    pulledRepresentation (shiftedRepresentation k w) (t.access (𝟙 _))
      (MirrorComparison.singleton a) =
      restrict ((singletonTest a).map t.forgetMap).src
        ((k.K.rep (ReflectedComposition.fixedCospan a).src).shiftQ
            ((inducedGrading w).val (MirrorComparison.singleton a))) :=
  congrArg (fun f => restrict f ((k.K.rep (ReflectedComposition.fixedCospan a).src).shiftQ
        ((inducedGrading w).val (MirrorComparison.singleton a))))
    (show (t.access (𝟙 _)).app (MirrorComparison.singleton a) =
        ((singletonTest a).map t.forgetMap).src from
      t.pairedForgetMap_app (MirrorComparison.singleton a))

lemma shiftedRepresentation_uniformPairing {m : SourceMarking r t k w} (cr : TransportedMarks m e) :
    UniformPairing m e := by
  intro P a
  exact without_expected_type flashing ((singletonTest a).map t.forgetMap) (t.forgetMap_we _).1
    (k.singletonMarking a)
    (w.singleton_val a).symm (fun d => RepresentsCup a t.main d e)
    (pulledRepresentation_eq (k := k) (w := w) a) (m.value (x := MirrorComparison.singleton a))
    (fun d l u h => without_expected_type heq_of_eq (cr a d l u ⟨(alignedObjects_singleton_iff r t a d).mp l, h⟩))

omit [CylinderReparam.IntervalOperations] in
private lemma graded {A : UnframedDiagram h Y} (P : SplitLift A) :
    pullbackLayer (P.shift w.grading) = (pullbackLayer P).shift (inducedGrading w) := by
  apply total_inj
  rw [pullbackLayer_total, total_shift, total_shift, pullbackLayer_total, zipped,
      inducedGrading_pullbackLayer]

lemma shiftedRepresentation_hasMarkedPairing (hm : HasGradedMarkings e t) (k : MarkingData t.E)
    (w : QuantumGrading h Y) :
    ∃ m : SourceMarking r t k w, TransportedMarks m e ∧ HasMarkedPairing (markedComparisonOf m) e
      (𝟙 _) (shiftedRepresentation k w) := by
  obtain ⟨n, rn, vn⟩ := hm k
  obtain ⟨m, r, v⟩ :=
    shiftedMarking rn (inducedGrading w) (pullbackLayer (shiftedRepresentation k w))
    (t.access (𝟙 _)) (graded k.pairedMarking) ((congrArg (t.pairedForgetMap ≫ ·) (below.map_id _)).trans (comp_id _))
  have cr : TransportedMarks m e :=
    fun a d l u h => eq_of_heq (v (MirrorComparison.singleton a) d l _ (vn a d l u h))
  exact ⟨m, cr, shiftedRepresentation_clear k w, m, .refl _, r,
      shiftedRepresentation_uniformPairing cr⟩

end

end OAI.Geometry.Skein.MirrorComparison

/-! ## Marks on meshes -/

namespace OAI.Geometry.Skein.MirrorComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle SpatialAlgebra Cylinder CupDescent
open OAI.CategoryTheory.DG.RepLift OAI.CategoryTheory.DG.TotalRepOver

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

section

variable {W : FramedDiagram h Y} {t : ComparisonSpan W}

private lemma pair_follow {A B C D E F P Q : DGCat} (u : P ⟶ Q)
    (v : P ⟶ A ⊗ B) (w : Q ⟶ C ⊗ D)
    (a : A ⟶ C) (b : B ⟶ D) (c : C ⟶ E) (d : D ⟶ F)
    (p : u ≫ w = v ≫ (a ⊗ₘ b)) :
    u ≫ w ≫ (c ⊗ₘ d) = v ≫ ((a ≫ c) ⊗ₘ (b ≫ d)) := by
  rw [← Category.assoc, p, Category.assoc, tensorHom_comp_tensorHom]

lemma CommonTarget.access_pairedMap (k : CommonTarget t) :
    t.access k.pairedMap = mapPair k.right k.turned := by
  refine SplitDiagram.Hom.ext (funext fun x => ?_)
  let y := (eraseSpacing h Y).obj x
  exact pair_follow (t.pairedForgetMap.app x) ((splitPair t.B).app x) ((splitPair t.E).app y)
    (t.forgetMap.app x) (t.reversedDiagramForgetMap.app x) (k.positiveMap.app y) (k.negativeMap.transposeOpp'.app y)
    (congrArg (fun m => m.app x) t.pairedForgetMap_splitPair)

end

section

variable {J : Type*} [Category* J] [HasProjections J]
    {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]
    {Q : D ⥤ DGCat} [Q.Braided]
    {X : SplitDiagram J D} {G : CategoryTheory.DG.RepDiagram Q X}

private lemma compatibleWithCuts_split
    (c : G.reduce.SplitQuasiIso)
    {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (s : Cuts p q) :
    FiberQuasi (G.total.split s) :=
  c s

end

lemma compatibleWithCuts_of_clear {A N : UnframedDiagram h Y} {G : KernelDiagram A N}
    (c : G.reduce.SplitQuasiIso) : CompatibleWithCuts G :=
  fun a => compatibleWithCuts_split c a

variable [CylinderReparam.IntervalOperations] {F : GlobalDiagram h} {r : Mirror F}
  {t : ComparisonSpan (framedDiagram Y F)}

section

variable {A N : UnframedDiagram h Y} {G : KernelDiagram A N}
    {f : t.B ⟶ below.obj A} {g : reversedDiagram t.B ⟶ below.obj N}

private def toSection
    (m : RepLift.MarkedSection (alignedObjects r t) (pullbackLayer G.reduce) (mapPair f g))
    (w : m.Natural) :
    MirrorComparison.MarkedSection (alignedObjects r t) G f g where
  get d l := m.value d l
  map a d l := m.value_map (w a) d l
  split c d l := m.value_split c d l
  unit u d l := m.value_unit u d l

variable {e : CupCap.CupSystem r}

lemma uniformPairing_markedSection {u : MirrorComparison.paired t.B ⟶ below.obj (tensorDiagram A N)}
    (leg : u = mapPair f g)
    (m : RepLift.MarkedSection (alignedObjects r t) (pullbackLayer G.reduce) u)
    (w : m.Natural) (p : UniformPairing m e) :
    ∃ n : MirrorComparison.MarkedSection (alignedObjects r t) G f g,
      n.CompatibleWithComparison e ∧ ∀ {x} d l, HEq (m.value (x := x) d l) (n.get d l) := by
  subst u
  refine ⟨toSection m w, ?_, fun _ _ => HEq.refl _⟩
  intro P a
  obtain ⟨i, j, k⟩ := p a
  exact ⟨i, j, fun d l u hu => k d l _ ⟨u, hu, rfl⟩⟩

end

private def MatchesCupClasses (b : CompatibleComparison t (mirrorIso Y r)) (e : CupCap.CupSystem r)
    (a : MirrorComparison.Color h Y Topology.Prism.unit)
    (U : DGModule (((singletonTest a).evalDiagram t.B).src)) :=
  ∃ i : DerivedHom (((singletonTest a).evalDiagram t.B).shiftedRepresentable (weight a)) U,
    IsIso i ∧ ∀ d g, MirrorPair a t.main d → RepresentsCup a t.main d e g →
      ∃ c : b.RelatedIso a d, HEq (DerivedHom.mapModuleH i (PointedTarget.shiftClass _ _ g))
        (GrassmannH.pure c.val.val)

lemma preservesCupClasses_of_evaluatesMarks {k : CommonTarget t} {m : k.ComparisonSection r} {l h0}
    (u : EvaluatesMarks m l h0) (e : CupCap.CupSystem r)
      (v : MarkedSection.CompatibleWithComparison m e) :
    (CompatibleComparison.mk k l h0).PreservesCupClasses e := by
  intro a
  have eq :
      k.restrictedDiagonal a = restrictedPair k.T.diagonal k.right k.turned
        (MirrorComparison.singleton a) := rfl
  change MatchesCupClasses ⟨k, l, h0⟩ e a (k.restrictedDiagonal a)
  rw [eq]
  obtain ⟨i, rj, w⟩ := v a
  refine ⟨i, rj, fun d g kd lit => ?_⟩
  have z := (alignedObjects_singleton_iff r t a d).mpr kd
  have h :
      DerivedHom.mapModuleH i (PointedTarget.shiftClass _ _ g) =
        m.get (x := MirrorComparison.singleton a) d z := w d z g lit
  obtain ⟨c, hc⟩ := u a d z
  exact ⟨c, (heq_of_eq h).trans hc⟩

variable {o : MarkedComparison r t} {e : CupCap.CupSystem r}

lemma hasMarkedPairing_shiny (b : MarkingCriterion e t)
    (G : KernelDiagram t.E (reversedDiagram t.E))
    (p : HasMarkedPairing o e (splitPair t.E) G.reduce) :
    TotalKernel.BirepresentableDiagram G.total := by
  obtain ⟨c, m, _, w, h⟩ := p
  obtain ⟨n, d, _⟩ := uniformPairing_markedSection t.pairedForgetMap_splitPair m w h
  exact b.birepresentable_total G n (compatibleWithCuts_of_clear c) d

lemma hasMarkedPairing_compatibleComparison (b : MarkingCriterion e t) (k : CommonTarget t)
    (p : HasMarkedPairing o e k.pairedMap k.T.diagonal.reduce) :
    ∃ f : CompatibleComparison t (mirrorIso Y r), f.PreservesCupClasses e ∧
      ∃ m : TargetMarking r f.toCommonTarget, MarkedComparison.IsEquivalent o
        (markedComparisonOf m) ∧ LiftedMarks m f := by
  obtain ⟨c, m, p, w, h⟩ := p
  obtain ⟨n, d, q⟩ := uniformPairing_markedSection k.access_pairedMap m w h
  obtain ⟨l, h0, u⟩ := b.read k n (compatibleWithCuts_of_clear c) d
  refine ⟨⟨k, l, h0⟩, preservesCupClasses_of_evaluatesMarks u e d, m, p, ?_⟩
  intro P a d l
  obtain ⟨j, e⟩ := u a d l
  exact ⟨j, (q (x := MirrorComparison.singleton a) d l).trans e⟩

end

end OAI.Geometry.Skein.MirrorComparison

namespace OAI.Geometry.Skein.MirrorComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle SpatialAlgebra Cylinder CupDescent
open OAI.CategoryTheory.DG.RepLift OAI.CategoryTheory.DG.TotalRepOver

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

attribute [local instance] DGCat.relativeDK

open ReflectedComposition in
private lemma new_reversedDiagram (E : UnframedDiagram h Y) (n : E.UnderlyingCofibrant) :
    (reversedDiagram E).UnderlyingCofibrant := by
  let R := reflectBoundaries h Y .unspaced
  let i : R ⋙ R ≅ 𝟭 _ :=
    NatIso.ofComponents (fun x => eqToIso (reverse_twice x))
      (fun f => (reverse_twice_map f).symm)
  let d := CategoryTheory.Equivalence.mk R R i.symm i
  have : R.IsEquivalence := d.isEquivalence_functor
  exact (SplitDiagram.underlyingCofibrant_iff_projectivelyCofibrant _).mpr
    ((SplitDiagram.projectivelyCofibrant_pull_iff (reversal_tight ..) E).mpr
    ((SplitDiagram.underlyingCofibrant_iff_projectivelyCofibrant E).mp n))

variable [CylinderReparam.IntervalOperations] {F : GlobalDiagram h} {r : Mirror F}
  {t : ComparisonSpan (framedDiagram Y F)}
    {e : CupCap.CupSystem r} {o : MarkedComparison r t}

private lemma ascension
    {A B : UnframedDiagram h Y}
    {v : MirrorComparison.paired t.E ⟶ A} {v' : MirrorComparison.paired t.E ⟶ B}
    {P : SplitLift A} {Q : SplitLift B} {f : A ⟶ B}
    (g : P.Hom Q f) (leg : v ≫ f = v') (d : WeakEq f)
    (hg : ∀ x, WeakEq (g.app x)) :
    HasMarkedPairing o e v P ↔ HasMarkedPairing o e v' Q :=
  hasMarkedPairing_iff g leg d hg

private lemma ascent {A B : UnframedDiagram h Y}
    {v : MirrorComparison.paired t.E ⟶ A} {v' : MirrorComparison.paired t.E ⟶ B}
    (f : A ⟶ B) (leg : v ≫ f = v') (d : WeakEq f)
    {P : SplitLift A} (p : HasMarkedPairing o e v P) :
    ∃ Q : SplitLift B, HasMarkedPairing o e v' Q := by
  obtain ⟨R, h, a, q⟩ := P.resolves
  have u : HasMarkedPairing o e v R :=
    (ascension a (comp_id _) (WeakEq.id _) q).mpr p
  obtain ⟨Q, b, k⟩ := R.exists_transfer h _ d
  exact ⟨Q, (ascension b leg d k).mp u⟩

private lemma firstProjection_tensorDiagram (s : t.E.Segal)
    {P : SplitLift (MirrorComparison.paired t.E)}
    (p : HasMarkedPairing o e (𝟙 _) P) :
    ∃ G : KernelDiagram t.E (reversedDiagram t.E), HasMarkedPairing o e
      (splitPair t.E) G.reduce := by
  have w : WeakEq (splitPair t.E) := fun x => s (ReflectedComposition.sides x)
  obtain ⟨Q, z⟩ := ascent _ (id_comp _) w p
  obtain ⟨G, j⟩ := Q.exists_reduce
  exact ⟨G, j.symm ▸ z⟩

section

variable {W : FramedDiagram h Y} {s : ComparisonSpan W}
    {G : KernelDiagram s.E (reversedDiagram s.E)}

private abbrev commonTargetOfRefinement (u : G.CommonModel) : CommonTarget s where
  T := u.T
  positiveMap := u.leftMap
  negativeMap := u.rightMap
  negativeMap_we := u.weakEq_rightMap
  positiveMap_we := u.weakEq_leftMap

end

private lemma tensorDiagram_ascension
    {A N A' N' : UnframedDiagram h Y}
    {v : MirrorComparison.paired t.E ⟶ tensorDiagram A N} {v' : MirrorComparison.paired t.E ⟶
        tensorDiagram A' N'}
    {G : KernelDiagram A N} {G' : KernelDiagram A' N'}
    {f : A.zip N ⟶ A'.zip N'}
    (g : G.Hom G' f) (leg : v ≫ f.postMap (tensor DGCat) = v')
    (d : WeakEq (f.postMap (tensor DGCat))) (hg : ∀ x, WeakEq (g.app x)) :
    HasMarkedPairing o e v G.reduce ↔ HasMarkedPairing o e v' G'.reduce :=
  ascension g.reduce leg d hg

omit [CylinderReparam.IntervalOperations] in
private lemma zip_we
    {A N A' N' : UnframedDiagram h Y} {f : A ⟶ A'} {g : N ⟶ N'}
    (wf : WeakEq f) (wg : WeakEq g) :
    WeakEq ((f.zip g).postMap (tensor DGCat)) :=
  fun x => WeakEq.tensor (wf x) (wg x)

private lemma firstProjection_pairedMap
    {G : KernelDiagram t.E (reversedDiagram t.E)}
    (u : G.CommonModel) (p : HasMarkedPairing o e (splitPair t.E) G.reduce) :
    HasMarkedPairing o e (commonTargetOfRefinement u).pairedMap u.T.diagonal.reduce := by
  let a := t.E.zip (reversedDiagram t.E)
  have eq : (SplitDiagram.Hom.postMap (tensor DGCat) (𝟙 a)) = 𝟙 _ :=
    SplitDiagram.Hom.ext (funext fun x => (tensor DGCat).map_id (a.obj x))
  have m : HasMarkedPairing o e (splitPair t.E) u.resolution.reduce :=
    (tensorDiagram_ascension u.toOriginal (by rw [eq, comp_id])
      (by rw [eq]; exact WeakEq.id _) u.toOriginal_quasi).mpr p
  exact (tensorDiagram_ascension u.toDiagonal rfl
    (zip_we u.weakEq_leftMap ((SplitDiagram.weakEq_transposeOpp' _).mpr u.weakEq_rightMap))
    u.toDiagonal_quasi).mp m

lemma exists_compatible_marked_comparison (s : t.E.Segal) (n : t.E.UnderlyingCofibrant)
    (b : MarkingCriterion e t) {P : SplitLift (MirrorComparison.paired t.E)}
    (p : HasMarkedPairing o e (𝟙 _) P) :
    ∃ f : CompatibleComparison t (mirrorIso Y r), f.PreservesCupClasses e ∧
      ∃ m : TargetMarking r f.toCommonTarget, MarkedComparison.IsEquivalent o
        (markedComparisonOf m) ∧ LiftedMarks m f := by
  obtain ⟨G, p⟩ := firstProjection_tensorDiagram s p
  have q : (reversedDiagram t.E).Segal :=
    fun _ _ _ _ _ c => s ((leadRS ..).cuts c)
  obtain ⟨u⟩ :=
    TotalKernel.exists_commonModel n (new_reversedDiagram t.E n) s q G
      (hasMarkedPairing_shiny b G p)
  exact hasMarkedPairing_compatibleComparison b (commonTargetOfRefinement u)
    (firstProjection_pairedMap u p)

end

end OAI.Geometry.Skein.MirrorComparison

namespace OAI.Geometry.Skein.MirrorComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle SpatialAlgebra Cylinder CupDescent
open OAI.CategoryTheory.DG.RepLift OAI.CategoryTheory.DG.TotalRepOver

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

theorem confluence [CylinderReparam.IntervalOperations] {F : GlobalDiagram h} {r : Mirror F}
    {e : CupCap.CupSystem r} {t : ComparisonSpan (framedDiagram Y F)}
    (ready : t.CofibrantPresentation)
    (s : ReflectedComposition.ArityRecursion h Y)
    (w : QuantumGrading h Y)
    (mint : HasGradedMarkings e t)
    (test : MarkingCriterion e t) :
    ∃ b : CompatibleComparison t (mirrorIso Y r), b.PreservesCupClasses e ∧
      HasComparisonData e b := by
  obtain ⟨K, u⟩ := s.wellFounded.exists_splitLift (ReflectedComposition.fixedDiagram t.E)
  let k := MarkingData.ofService s K u
    (s.wellFounded.segal_of_bicartesian K (ready.kReady.pull (FixedSubcategory.preservesCuts _)) u)
  obtain ⟨m, c, z⟩ := shiftedRepresentation_hasMarkedPairing mint k w
  obtain ⟨b, g, n, p, a⟩ :=
    exists_compatible_marked_comparison ready.segal ready.underlyingCofibrant test z
  exact ⟨b, g, s, k, w, u, m, n, c, a, p⟩

end

end OAI.Geometry.Skein.MirrorComparison

namespace OAI.Geometry.Skein.MirrorComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle SpatialAlgebra Cylinder

attribute [local instance] DGCat.relativeDK

theorem compatibleComparison_cert {I : Type} {h : PhaseMode}
    (Y : I → Manifold.Collars.OrientedManifold 2) {F : GlobalDiagram h}
    (s : IsLocal F) (r : Mirror F) [CylinderReparam.IntervalOperations] (e : CupCap.CupSystem r) :
    ∃ t : ComparisonSpan (framedDiagram Y F), t.CofibrantPresentation ∧
      ∃ b : CompatibleComparison t (mirrorIso Y r), b.PreservesCupClasses e ∧
        HasComparisonData e b := by
  obtain ⟨t, p⟩ := exists_comparisonSpan Y s
  exact ⟨t, p, confluence p (ReflectedComposition.arityRecursion h Y) (quantumGrading h Y)
    (hasGradedMarkings s (ReflectedComposition.cupLaws t e s p.segal)) (markingCriterion s p e)⟩

open OAI.CategoryTheory.DG.CenteredDiagram

def comparisonOfPairings (ok : ProducesComparisons DoubledAlgebra.pathRepFunctor) :
    ComparisonProvider :=
  ⟨DoubledAlgebra.pathRepFunctor, CyclicModule.coconeRestrictions,
      CyclicModule.coconeRestrictions_compatibleAction, ok⟩

end

end OAI.Geometry.Skein.MirrorComparison

namespace OAI.Geometry.Skein.MirrorComparison

noncomputable section

def comparisonProvider : ComparisonProvider :=
  comparisonOfPairings (by
    intro I h Y F s r _ e
    obtain ⟨t, a, b, g, c⟩ := compatibleComparison_cert Y s r e
    exact ⟨t, a, b, g, overlap e b c⟩)

end

end OAI.Geometry.Skein.MirrorComparison
