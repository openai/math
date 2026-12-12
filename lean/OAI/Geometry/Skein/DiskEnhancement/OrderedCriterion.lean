import OAI.Geometry.Skein.CouponArray.SeparatedEnds
import OAI.Geometry.Skein.DiskEnhancement.BinaryInterchange
import OAI.Geometry.Skein.DiskEnhancement.GradedLabels
import OAI.Geometry.Skein.DiskEnhancement.OrderedBoundaries
import OAI.Geometry.Skein.DiskEnhancement.TensorRigidity

/-!
Coherence, interchange and generation on ordered boundaries suffice to enhance the disk action on
all boundary configurations.
-/

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open SpatialAlgebra SignedDisk TangleCategory Skein

variable [IntervalOperations]

theorem stackingAgrees_tracks (C : CylinderAlgebra .bare) (T : TangleOperations) :
    StackingAgrees C T :=
  stackingAgrees T
    (fun x y z a b => half_eq_x T x y z (castAct a) (castAct b))
    (fun x y z => (half_l ..).trans (T.stack_eq x y z).1.symm)
    (fun x y z => (half_r ..).trans (T.stack_eq x y z).2.1.symm)

def pairComposition {N : Type*} (S : EnrichedComposition N) (x y z : N × N) :
    ProductComposition.cell S x y ⊗ ProductComposition.cell S y z ⟶ ProductComposition.cell S x z :=
  tensorCompose (S.mul x.1 y.1 z.1) (S.mul x.2 y.2 z.2)

omit [IntervalOperations] in
lemma comb_eq {N : Type*} (S : EnrichedComposition N) (x y z : N × N) :
    ProductComposition.composePair S x y z = pairComposition S x y z := by
  apply four_ext
  intros
  rw [ProductComposition.composePair_apply, pairComposition, map_tensorCompose]

open CompositionSystem

variable {C : CylinderAlgebra .bare} {o : PrismExtension C} {A : (point C).Lift}

abbrev pointComposition (A : (point C).Lift) := A.composition (pointUnits C)

abbrev orderedComposition (B : (orderedSystem C).Lift) := B.composition (orderedUnits C)

namespace FamilyEnhancement

abbrev familyComposition (E : FamilyEnhancement o A) (P : Topology.Prism) :=
  (E.enhancement P).composition (familyUnits o P)

variable {P : Topology.Prism} (E : FamilyEnhancement o A)

def cross (p : P) : (E.familyComposition P).ComparisonMap (pointComposition A) (evalBoundary p) :=
  (E.evaluate p).cross (evalMap_preserves o p) (evalMap_fullyFaithful o p)

variable {D : MarkedDG.MapClass}

omit [IntervalOperations] in
private lemma comparisonMap {N M I J : Type*} {S : EnrichedComposition N}
    {T : EnrichedComposition M} {r : N → M}
    (c : S.ComparisonMap T r)
    (i : I → N) (f : I → J) (j : J → M) (e : ∀ x, r (i x) = j (f x))
    (s : Function.Surjective f) :
    (S.along i).Strong D ↔ (T.along j).Strong D := by
  let u : (S.along i).ComparisonMap (T.along (r ∘ i)) id :=
    ⟨fun x y => c.cell _ _, fun _ _ => c.dk _ _, fun _ => c.point _, fun _ _ _ => c.mul ..⟩
  rw [u.strong Function.surjective_id, show r ∘ i = j ∘ f from funext e]
  exact ((T.along j).toSelf f).strong s

include E in
lemma connectivity_strong {J : Type*} {j : J → FrameRow} {p q : P} (h : ConnectsTo P p q j)
    (s : ((pointComposition A).along j).Strong D) : (pointComposition A).Strong D := by
  have u :=
    (comparisonMap (E.cross q) ConnectingFamily.boundary ConnectingFamily.destination j
        ConnectingFamily.sample_eq
    (fun x => ⟨⟨CouponArray.VertexLabel.stationary P (j x), x, rfl⟩, rfl⟩)).mpr s
  refine (comparisonMap (E.cross p) ConnectingFamily.boundary (evalBoundary p ∘
        ConnectingFamily.boundary) id (fun _ => rfl) ?_).mp u
  intro x
  obtain ⟨y, t, rfl, e⟩ := h x
  exact ⟨⟨y, t, e⟩, rfl⟩

lemma strong (s : (pointComposition A).Strong D) (P : Topology.Prism) :
    (E.familyComposition P).Strong D :=
  ((E.cross P.point).strong (fun x => ⟨CouponArray.VertexLabel.stationary P x, rfl⟩)).mpr s

end FamilyEnhancement

/-! Transfer of a bridge over binary vertical squares. -/

section
variable {X Y Z A B C X' Y' Z' A' B' C' : MarkedDG}
variable {m : X ⊗ Y ⟶ Z} {n : A ⊗ B ⟶ C}
    {f : X ⟶ A} {g : Y ⟶ B} {h : Z ⟶ C}
    {m' : X' ⊗ Y' ⟶ Z'} {n' : A' ⊗ B' ⟶ C'}
    {f' : X' ⟶ A'} {g' : Y' ⟶ B'} {h' : Z' ⟶ C'}
    {x : X ⟶ X'} {y : Y ⟶ Y'} {z : Z ⟶ Z'}
    {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'}

omit [IntervalOperations] in
lemma transfer_iff
    (u : m ≫ z = (x ⊗ₘ y) ≫ m')
    (v : n ≫ c = (a ⊗ₘ b) ≫ n')
    (p : f ≫ a = x ≫ f') (q : g ≫ b = y ≫ g') (r : h ≫ c = z ≫ h') :
    (m ≫ h) ≫ c = ((f ⊗ₘ g) ≫ n) ≫ c ↔
    (x ⊗ₘ y) ≫ m' ≫ h' = (x ⊗ₘ y) ≫ (f' ⊗ₘ g') ≫ n' := by
  rw [Category.assoc, Category.assoc, r, v, ← Category.assoc, u,
    ← Category.assoc (f ⊗ₘ g), tensorHom_comp_tensorHom, p, q,
    ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc]

end

abbrev BoundaryPair := OrderedConfig × OrderedConfig

abbrev boundaries (x : BoundaryPair) : FrameRow × FrameRow := (x.1.config, x.2.config)

abbrev juxtapose {T : TangleOperations} (J : Juxtaposition T) (e : SignedDisk.OrderedPair)
    (x : BoundaryPair) :=
  J.cat e x.1 x.2

abbrev besideMove {T : TangleOperations} (J : Juxtaposition T) (e : SignedDisk.OrderedPair)
    (x y : BoundaryPair) :
    Composition J x.1 y.1 x.2 y.2 (juxtapose J e x) (juxtapose J e y) := .beside ..

variable {F : GlobalDiagram .bare} {s : IsLocal F}

namespace StackComparison
variable {l : DiskCohomologyMap C F} (u : StackComparison A s l)
variable {T : TangleOperations} {J : Juxtaposition T}
variable {p q r t i j : OrderedConfig} (m : Composition J p q r t i j)

def liftMove :
    A.cat p.config q.config ⊗ A.cat r.config t.config ⟶ A.cat i.config j.config :=
  inv (u.step .. ⊗ₘ u.step ..) ≫ s.pair (ordinaryBinary m.actual) ≫ u.step ..

lemma liftMove_step :
    s.pair (ordinaryBinary m.actual) ≫ u.step i.config j.config =
      (u.step p.config q.config ⊗ₘ u.step r.config t.config) ≫ u.liftMove m :=
  (IsIso.hom_inv_id_assoc ..).symm

lemma liftMove_over (h : ReadMoves s J l) :
    DGModel.Over ((A.cell p.config q.config).box (A.cell r.config t.config))
      (A.cell i.config j.config) (u.liftMove m) (ordinaryOperation C m) := by
  let e := u.step p.config q.config ⊗ₘ u.step r.config t.config
  let : IsIso e.cohomology :=
    inferInstanceAs (IsIso (MarkedDG.cohomology.map e))
  apply (cancel_epi e.cohomology).mp
  rw [← Category.assoc, ← Category.assoc, ← MarkedDG.comp_cohomology]
  unfold e
  rw [← liftMove_step, MarkedDG.comp_cohomology, Category.assoc, u.over, h m,
      MarkedDG.tensor_cohomology]
  congr 1
  rw [← u.over, ← u.over, ← tensorHom_comp_tensorHom]
  rfl

lemma liftMove_besideMove (J : Juxtaposition T) (e : SignedDisk.OrderedPair)
    (x y z : BoundaryPair) :
    pairComposition (pointComposition A) (boundaries x) (boundaries y) (boundaries z) ≫
      u.liftMove (besideMove J e x z) =
      (u.liftMove (besideMove J e x y) ⊗ₘ u.liftMove (besideMove J e y z)) ≫
        A.mul (juxtapose J e x).config (juxtapose J e y).config (juxtapose J e z).config := by
  have g := transfer_iff
    (tensorCompose_compatibleMap (u.square x.1.config y.1.config z.1.config) (u.square x.2.config y.2.config z.2.config))
    (u.square (juxtapose J e x).config (juxtapose J e y).config (juxtapose J e z).config)
    (u.liftMove_step (besideMove J e x y)) (u.liftMove_step (besideMove J e y z)) (u.liftMove_step (besideMove J e x z))
  exact (cancel_epi _).mp (g.mp (congrArg (· ≫ _) (halfComposition_interchange T e.toSplitPlace (boundaries x)
          (boundaries y) (boundaries z) s)))

end StackComparison

variable [HasMovieOperations] {K : BallOperations} {k : CylinderModels K}
  {films : FilmComposition K} {P : Placements K}
variable {S : Sector} {V : TangleAction K P.toTangleOperations S}
variable {c : BareComparison k films P} {M : TangleComparison films P V}
variable {B : (orderedSystem (k.obj .bare)).Lift} (b : OrderedEnhancement c M B)

abbrev horizontalMap (e : SignedDisk.OrderedPair) (x y : BoundaryPair) :=
  b.gradedComparison.act (besideMove V.juxtaposition e x y)

structure CoherenceLaws : Prop where
  coherent : B.Coherent (orderedUnits _)
  square (e : SignedDisk.OrderedPair) (x y z : BoundaryPair) :
    pairComposition (orderedComposition B) x y z ≫ horizontalMap b e x z =
      (horizontalMap b e x y ⊗ₘ horizontalMap b e y z) ≫ B.mul _ _ _

structure GenerationLaws (D : MarkedDG.MapClass) : Prop where
  strong : (orderedComposition B).Strong D
  horizontal (e : SignedDisk.OrderedPair) (x y : BoundaryPair) : MarkedDG.QuasiFullyFaithful (horizontalMap b e x y)
  nullary : MarkedDG.QuasiFullyFaithful ((B.cat .nil .nil).point (DiskEnhancement.idle _))
  bare (p q : OrderedConfig) (i : orderedTangle p q) :
    CouponArray.DistinctProjections i → MarkedDG.CoherentScalar.PureDegreeZero ((B.cat p q).dg.homComplex i i)

structure OrderedCriterion (c : BareComparison k films P) (M : TangleComparison films P V)
    (D : MarkedDG.MapClass) :
    Prop where
  coherenceLaws {B : (orderedSystem (k.obj .bare)).Lift} (b : OrderedEnhancement c M B) : CoherenceLaws b
  generationLaws {B : (orderedSystem (k.obj .bare)).Lift} (b : OrderedEnhancement c M B) : GenerationLaws b D

namespace OrderedCriterion

variable {A : (point (k.obj .bare)).Lift}
variable {l : DiskCohomologyMap (k.obj .bare) F}
variable {D : MarkedDG.MapClass}
variable (h : OrderedCriterion c M D)
variable (a : OrderedEnhancement c M (A.along OrderedConfig.config))

include h in
lemma horizontalMap_eq (e : ReadMoves s V.juxtaposition l)
    (u : StackComparison A s l) (f : SignedDisk.OrderedPair) (x y : BoundaryPair) :
    horizontalMap a f x y = u.liftMove (besideMove V.juxtaposition f x y) := by
  refine ProductComposition.unique (h.generationLaws a).strong
    (D := fun x y => A.cat (juxtapose V.juxtaposition f x).config (juxtapose V.juxtaposition f y).config)
    (f := horizontalMap a f) (g := fun x y => u.liftMove (besideMove V.juxtaposition f x y))
    ?_ ((h.generationLaws a).horizontal f) ?_ x y
  · exact fun i j => (a.gradedComparison.correct _).over.mat.trans (u.liftMove_over _ e).mat.symm
  intro i j k
  rw [comb_eq]
  exact ⟨_, (h.coherenceLaws a).square f i j k, u.liftMove_besideMove V.juxtaposition f i j k⟩

include h in
lemma moves (e : ReadMoves s V.juxtaposition l)
    (u : StackComparison A s l) {p q r t i j} (m : Composition V.juxtaposition p q r t i j) :
    s.pair (ordinaryBinary m.actual) ≫ u.step i.config j.config =
      (u.step p.config q.config ⊗ₘ u.step r.config t.config) ≫ a.gradedComparison.act m := by
  cases m with
  | stack =>
    rw [← a.x]
    refine Eq.trans ?_ (u.square p.config q.config t.config)
    exact congrArg (· ≫ _) (pair_halfComposition P.toTangleOperations s p.config q.config t.config).symm
  | beside f =>
    exact (u.liftMove_step _).trans
      (congrArg (_ ≫ ·) (h.horizontalMap_eq a e u f (p, r) (q, t)).symm)

end OrderedCriterion

abbrev ConnectsToOrdered : Prop :=
  ∃ (P : Topology.Prism) (p q : P), ConnectsTo P p q OrderedConfig.config

lemma OrderedCriterion.rigidEnhancement {D : MarkedDG.MapClass} (h : OrderedCriterion c M D)
    (o : PrismExtension (k.obj .bare)) (paved : ConnectsToOrdered) :
    Nonempty (RigidEnhancement c M) := by
  have coup := stackingAgrees_tracks (k.obj .bare) P.toTangleOperations
  obtain ⟨B, ⟨b⟩⟩ := exists_orderedEnhancement c M coup
  obtain ⟨_, _, _, s⟩ := paved
  obtain ⟨A, w, ⟨g⟩⟩ := connectivity_coherent o s (h.coherenceLaws b).coherent
  let a := b.pull g
  have r := Lift.rigid_strong (h.generationLaws a).strong
  exact ⟨⟨A, w.associative, w.unital, .of_core (connectivity_core s o) r,
    RealizesOrdinary.canonical A _ coup, a, h.moves a⟩⟩

lemma RigidEnhancement.familyEnhancement (a : RigidEnhancement c M)
    (o : PrismExtension (k.obj .bare)) :
    Nonempty (FamilyEnhancement o a.lift) :=
  exists_familyEnhancement o _ ⟨a.associative, a.unital⟩ a.rigid

lemma OrderedCriterion.strong {D : MarkedDG.MapClass} (h : OrderedCriterion c M D)
    (a : RigidEnhancement c M)
    (o : PrismExtension (k.obj .bare)) (paved : ConnectsToOrdered) :
    (pointComposition a.lift).Strong D := by
  obtain ⟨_, _, _, s⟩ := paved
  exact (a.familyEnhancement o).some.connectivity_strong s
    (h.generationLaws a.orderedEnhancement).strong

end

/-! Spine-shaped tests for tagged diagrams. -/

namespace LabelFamily

open OAI.CategoryTheory.DG.MarkedDG
variable {A B C D X : MarkedDG}

abbrev Tester (A : MarkedDG) := ∀ T : LabelFamily, T.obj A → Prop

def tensorTester (P : Tester A) (Q : Tester B) : Tester (A ⊗ B) :=
  fun T a => ∃ x y, P T x ∧ Q T y ∧ a = T.pair x y

def RepresentableBySupportedMap (P : Tester A) : Prop :=
  ∃ (I : Type) (_ : Finite I) (v : I → MarkedDG),
    ∀ (J : Type) {W : J → MarkedDG} (S : IndexedTensor W) (r : I ↪ J), (∀ i, W (r i) = v i) →
    ∃ q : SupportedMap S.diagram A, q.support = Set.range r ∧ IsIso q.map ∧
      ∀ (T : LabelFamily) a, P T (q.eval a)

lemma representableBySupportedMap : RepresentableBySupportedMap (A := A) (fun _ _ => True) := by
  refine ⟨Unit, inferInstance, fun _ => A, fun J W S r e => ?_⟩
  obtain rfl := e ()
  refine ⟨S.var (r ()), ?_, inferInstanceAs (IsIso (S.singletonIso _).hom), by simp⟩
  ext
  exact ⟨fun e => ⟨(), Eq.symm e⟩, by rintro ⟨_, rfl⟩; rfl⟩

lemma RepresentableBySupportedMap.tensorTester {P : Tester A} {Q : Tester B}
    (hp : RepresentableBySupportedMap P) (hq : RepresentableBySupportedMap Q) :
    RepresentableBySupportedMap (tensorTester P Q) := by
  obtain ⟨I, _, v, x⟩ := hp
  obtain ⟨J, _, w, y⟩ := hq
  refine ⟨I ⊕ J, inferInstance, Sum.elim v w, fun K W S r e => ?_⟩
  obtain ⟨s, a, _, g⟩ := x K S ⟨fun i => r (.inl i), fun _ _ h => Sum.inl.inj (r.injective h)⟩
    (fun i => e (.inl i))
  obtain ⟨t, b, _, f⟩ := y K S ⟨fun i => r (.inr i), fun _ _ h => Sum.inr.inj (r.injective h)⟩
    (fun i => e (.inr i))
  have d : Disjoint s.support t.support := by
    rw [a, b, Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    cases r.injective h
  refine ⟨s.pair t d, ?_, ?_, ?_⟩
  · change s.support ∪ t.support = _
    ext i
    rw [a, b]
    simp [Sum.exists]
  · dsimp only [SupportedMap.pair, SupportedMap.pairAt]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (S.strong _) _
  intro T u
  exact ⟨_, _, g T u, f T u, SupportedMap.pair_eval ..⟩

lemma RepresentableBySupportedMap.detect {P : Tester A} (hp : RepresentableBySupportedMap P)
    {f g : A ⟶ X} {p}
    (k : ∀ (T : LabelFamily) a, P T a →
      T.RelatedBy (T.map f a) (T.map g a) (fun i => p (T.valueAt a i))) :
    Comparison f g p := by
  obtain ⟨I, _, v, s⟩ := hp
  obtain ⟨⟨b, q⟩, e, h, t⟩ := s I (IndexedTensor.choose v) (.refl _) (fun _ => rfl)
  obtain rfl : b = Set.univ := e.trans (Set.range_id)
  have : IsIso q := h
  exact detect_iso (IndexedTensor.choose v).strong (asIso q) (fun T a => k T _ (t T a))

lemma triple {f g : (A ⊗ B) ⊗ C ⟶ X} {p}
    (k : ∀ (T : LabelFamily) a b c,
      T.RelatedBy (T.map f (T.pair (T.pair a b) c)) (T.map g (T.pair (T.pair a b) c))
        (fun i => p ((T.valueAt a i, T.valueAt b i), T.valueAt c i))) :
    Comparison f g p := by
  apply ((representableBySupportedMap.tensorTester representableBySupportedMap).tensorTester
      representableBySupportedMap).detect
  rintro T _ ⟨_, _, ⟨_, _, _, _, rfl⟩, _, rfl⟩
  simp only [T.valueAt_pair]
  exact k ..

lemma four_ext {f g : (A ⊗ B) ⊗ (C ⊗ D) ⟶ X}
    (k : ∀ (T : LabelFamily) a b c d,
      T.map f (T.pair (T.pair a b) (T.pair c d)) =
      T.map g (T.pair (T.pair a b) (T.pair c d))) : f = g := by
  apply comparison_one.mp
  apply ((representableBySupportedMap.tensorTester representableBySupportedMap).tensorTester
      (representableBySupportedMap.tensorTester representableBySupportedMap)).detect
  rintro T _ ⟨_, _, ⟨_, _, _, _, rfl⟩, ⟨_, _, _, _, rfl⟩, rfl⟩
  exact T.one.mpr (k ..)

end LabelFamily

open DGModel OAI.CategoryTheory.DG.MarkedDG

lemma DGModel.LiftedPair.post {X Y : CohomologyCat} {A : DGModel X} {B : DGModel Y} {Z : MarkedDG}
    (P : LiftedPair A B) {f : B.cat ⟶ Z} {φ : Y ⟶ Z.cohomologyObj}
    (o : Over B (canonical _) f φ)
    (ff : CohomologyCat.QuasiFullyFaithful φ)
    (h : Comparison (P.s ≫ f) (P.t ≫ f) (fun i => φ.arrowUnit (P.p i))) :
    P.ComparisonLifts := by
  apply o.post_liftsComparison ff
  · intro i; rw [P.os.obj, P.ot.obj]; exact P.via.representsIso i
  exact h.congr (fun i => (CohomologyCat.id_arrowUnit (φ.arrowUnit (P.p i))).symm)

namespace CompositionSystem.Lift

variable {N : Type*} {L : CompositionSystem N} {A : L.Lift}
variable {X : N → N → MarkedDG} {f : ∀ x y, A.cat x y ⟶ X x y} {φ : ∀ x y, L.cell x y ⟶
    (X x y).cohomologyObj}

def TestAt
    (f : ∀ x y, A.cat x y ⟶ X x y) (φ : ∀ x y, L.cell x y ⟶ (X x y).cohomologyObj)
    (T : LabelFamily) {x y : N} (a b : T.obj (A.cat x y))
    (p : T.Parameters → ArrowUnit (L.cell x y).dg) :=
  T.RelatedBy (T.map (f x y) a) (T.map (f x y) b) (fun i => (φ x y).arrowUnit (p i))

theorem test_coherent {U : L.UnitConstraints}
    (o : ∀ x y, Over (A.cell x y) (canonical _) (f x y) (φ x y))
    (ff : ∀ x y, CohomologyCat.QuasiFullyFaithful (φ x y))
    (left : ∀ (x y) (T : LabelFamily) (a : T.obj (A.cat x y)),
      TestAt f φ T (A.stack T.toLaxLabels (A.modelObject T.toLaxLabels (U.unit x)) a) a
        (fun i => U.left (T.valueAt a i)))
    (right : ∀ (x y) (T : LabelFamily) (a : T.obj (A.cat x y)),
      TestAt f φ T (A.stack T.toLaxLabels a (A.modelObject T.toLaxLabels (U.unit y))) a
        (fun i => U.right (T.valueAt a i)))
    (assoc : ∀ (x y z w) (T : LabelFamily) (a : T.obj (A.cat x y)) (b : T.obj (A.cat y z))
        (c : T.obj (A.cat z w)),
      TestAt f φ T
        (A.stack T.toLaxLabels (A.stack T.toLaxLabels a b) c)
        (A.stack T.toLaxLabels a (A.stack T.toLaxLabels b c))
        (fun i => L.assoc (T.valueAt a i) (T.valueAt b i) (T.valueAt c i))) :
    A.Coherent U := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z w
    apply (A.assocPair x y z w).post (o x w) (ff x w)
    apply LabelFamily.triple
    intro T a b c
    simp only [assocPair, LaxLabels.map_comp, LaxLabels.map_tensor, LaxLabels.map_id,
        LaxLabels.assoc]
    exact assoc x y z w T a b c

  · intro x y
    apply (A.leftUnitPair U x y).post (o x y) (ff x y)
    apply LabelFamily.detect
    intro T a
    simp only [leftUnitPair, LaxLabels.map_comp, LaxLabels.map_id, A.laxLabels_prefix]
    exact left x y T a
  intro x y
  apply (A.rightUnitPair U x y).post (o x y) (ff x y)
  apply LabelFamily.detect
  intro T a
  simp only [rightUnitPair, LaxLabels.map_comp, LaxLabels.map_id, A.laxLabels_append]
  exact right x y T a

end CompositionSystem.Lift

end

end OAI.Geometry.Skein.DiskEnhancement
