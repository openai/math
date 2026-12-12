import OAI.Geometry.ExoticSphere.Holonomy.JoiningConfigurations

/-!
A smooth family of disk configurations defines a marking over the interval whose endpoint maps
transport morphism classes.
-/

/-! ## Motion calculation -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Holonomy.PlacementComparison

open OAI.CategoryTheory.DG _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords
open Function Set

attribute [local instance] DGCat.relativeDK
attribute [local irreducible] tensor Cochain.coh

open OAI.CategoryTheory.GroupoidCoefficients
  OAI.CategoryTheory.GroupoidCoefficients.MatrixEvaluation
variable {h : PhaseMode} {A : Atlas} {R : PhasedCategories} {b : CylinderOps} {F G J : ProductChart}
  {D : AnnularModelAt R b models h}

open MarkedDiagram

variable {c : StandardLabels h} {M : Marked h} {l : WireTransport R h}
  (m : MarkedComparison c.band M) (d : SurfaceRealization M D l)

open unitInterval
open Manifold.Gluing Manifold.Cutting Skein.Cylinder Skein.PhasedTangle Skein.FramedFamily

lemma smoothFamilyOn_pp {f : I → DirectEmbedding F G} (a : SmoothFamilyOn (vec ℝ) f) :
    PlacementPiecewiseSmooth (fun t => (f t).place) := by
  obtain ⟨r, e⟩ := exists_retract (s := I) ⟨0, by simp⟩
  apply plotFilter_iff.mpr
  refine .of_forall fun _ p b => ?_
  have k : SmoothChangeOn p.P (vec ℝ) p.s I (Subtype.val ∘ p.r) :=
    ⟨fun x _ => (p.r x).prop, b.smooth⟩
  have w : PlacementFamily (vec ℝ) I (fun t => (f (r t)).place) := a r e
  simpa only [Function.comp_apply, e] using w.reparam k

structure DiskMotion (h : PhaseMode) (F : ProductChart) where
  s : DiskWords h
  directEmbedding : I → s.Pos → DirectEmbedding disk F
  disjointImages (t) : Pairwise fun i j => Disjoint (range (directEmbedding t i).base) (range (directEmbedding t j).base)
  smooth (i) : PlacementPiecewiseSmooth (fun t => (directEmbedding t i).place)

namespace DiskMotion

variable (p : DiskMotion h F)

def atTime (t : I) : PlacedDisks h F where
  words := p.s
  directEmbedding := p.directEmbedding t
  disjointImages := p.disjointImages t

def embeddingFamily (i : p.s.Pos) : EmbeddingFamily Topology.Prism.interval disk F where
  embedding t := (p.directEmbedding t i).toFiberEmbedding
  smooth := p.smooth i
  bit t := (p.directEmbedding t i).direct

def still (x : PlacedDisks h F) : DiskMotion h F where
  s := x.words
  directEmbedding _ := x.directEmbedding
  disjointImages _ := x.disjointImages
  smooth _ := .const _

def pushforward (x : PlacedDisks h F) (f : I → DirectEmbedding F G) (a : SmoothFamilyOn (vec ℝ) f) :
    DiskMotion h G where
  s := x.words
  directEmbedding t := (x.pushforward (f t)).directEmbedding
  disjointImages t := (x.pushforward (f t)).disjointImages
  smooth i := (PlacementPiecewiseSmooth.const (x.directEmbedding i).place).thenP (smoothFamilyOn_pp a)

def join (x : PlacedDisks h F) (y : PlacedDisks h G)
    (f : I → SplitDirectEmbedding F G J)
    (a : SmoothFamilyOn (vec ℝ) (fun t => (f t).l))
    (b : SmoothFamilyOn (vec ℝ) (fun t => (f t).r)) : DiskMotion h J where
  s := x.words.append y.words
  directEmbedding t := (x.join (f t) y).directEmbedding
  disjointImages t := (x.join (f t) y).disjointImages
  smooth i := by
    change Fin (x.words.n+y.words.n) at i
    cases i using Fin.addCases <;> rename_i i
    · simp only [PlacedDisks.join, Fin.append_left]
      exact (pushforward x _ a).smooth i
    · simp only [PlacedDisks.join, Fin.append_right]
      exact (pushforward y _ b).smooth i

end DiskMotion

abbrev extendedAtlas (F : ProductChart) := (singletonAtlas F).withDisk

abbrev surfaceIndex (F : ProductChart) := (singletonAtlas F).send ()

abbrev intervalContext (F : ProductChart) : AtlasContexts (extendedAtlas F) :=
  AtlasContexts.one Topology.Prism.interval (surfaceIndex F)

abbrev wordContexts (h : PhaseMode) (F : ProductChart) :=
  diskWordContextWide h (singletonAtlas F).base

abbrev pointMap (t : I) : Topology.Prism.unit ⟶ Topology.Prism.interval := Topology.Prism.const _ t

lemma active_pointMap (F : ProductChart) (t : I) :
    Active ((intervalContext F).step (pointMap t)) :=
  AtlasContexts.active_step _ _

abbrev PathLabel (h : PhaseMode) (F : ProductChart) :=
  Spot (wordContexts h F) (intervalContext F)

abbrev surfaceMark (g : PlacedDisks h F) :=
  g.spotWide (singletonAtlas F).base (surfaceIndex F)

namespace DiskMotion
variable (p : DiskMotion h F)

abbrev line : wordContexts h F p.s ⟶ intervalContext F :=
  AtlasContexts.morphism (Topology.Prism.const _ Topology.Prism.unit.point)
    (fun _ => DisjointFamily.full p.embeddingFamily (fun _ _ e t => p.disjointImages t e)
        (fun _ _ => rfl))
    (fun _ _ _ _ _ => Subsingleton.elim ..)

lemma active : Active p.line :=
  (AtlasContexts.active_iff _).mpr fun _ => ⟨(0 : Fin 1), trivial⟩

lemma at_line (t : I) :
    p.line ≫ (intervalContext F).step (pointMap t) =
      (p.atTime t).placeAtlas (singletonAtlas F).base (surfaceIndex F) := by
  apply AtlasContexts.ext (Topology.Prism.ext (fun _ => Topology.Prism.unit_eq ..))
  intro i
  rw [AtlasContexts.disjointFamily_comp_step]
  refine DisjointFamily.ext (fun _ => Iff.rfl) ?_
  intro j _ _
  exact EmbeddingFamily.ext (fun _ => rfl)

def pathLabel : PathLabel h F :=
  transport _ p.active (projectLabel _ _)

lemma pathLabel_end (t : I) :
    transport _ (active_pointMap F t) p.pathLabel = surfaceMark (p.atTime t) := by
  rw [pathLabel, ← transport_active_comp]
  exact transport_active_congr _ _ _ _ (p.at_line t)

end DiskMotion

def ExtendsMarks (p : PathLabel h F) (x : I → Configuration D F) : Prop :=
  ∀ t, transport _ (active_pointMap F t) p = surfaceMark (placedDisks (x t))

lemma DiskMotion.extendsMarks (p : DiskMotion h F) (x : I → Configuration D F)
    (a : ∀ t, placedDisks (x t) = p.atTime t) :
    ExtendsMarks p.pathLabel x :=
  fun t => by rw [a, p.pathLabel_end]

lemma extendsMarks_const (x : Configuration D F) :
    ∃ p, ExtendsMarks p (fun _ => x) :=
  ⟨_, (DiskMotion.still (placedDisks x)).extendsMarks _ (fun _ => rfl)⟩

lemma extendsMarks_shift (x : Configuration D F) (f : I → DirectEmbedding F G)
    (a : SmoothFamilyOn (vec ℝ) f) :
    ∃ p, ExtendsMarks p (fun t => x.pushforward (f t)) :=
  ⟨_, (DiskMotion.pushforward (placedDisks x) f a).extendsMarks _ (fun _ => placedDisks_shift ..)⟩

lemma extendsMarks_join (x : Configuration D F) (y : Configuration D G)
    (f : I → SplitDirectEmbedding F G J)
    (a : SmoothFamilyOn (vec ℝ) (fun t => (f t).l))
    (b : SmoothFamilyOn (vec ℝ) (fun t => (f t).r)) :
    ∃ p, ExtendsMarks p (fun t => x.join (f t) y) :=
  ⟨_, (DiskMotion.join (placedDisks x) (placedDisks y) f a b).extendsMarks _
      (fun _ => placedDisks_join ..)⟩

variable (s : F.Decomposable)

abbrev singletonAtlasComparisonWitness : (singletonAtlas F).Decomposable := fun _ => s

abbrev singletonAtlasLocal (B : Marked h) :=
  localWide (singletonAtlasComparisonWitness s) (singletonAtlas F).base B

abbrev markedFiber (B : Marked h) (p : PathLabel h F) :
    (B.base.obj (pathContext s)).Obj :=
  labelAt _ p (singletonAtlasLocal s B)

lemma markedFiber_end (B : Marked h) {p : PathLabel h F} {x : I → Configuration D F}
    (g : ExtendsMarks p x) (t : I) :
    (B.base.map (active_endAt s t)).obj (markedFiber s B p) =
      (placedDisks (x t)).imageMark s B :=
  congrArg (fun q => labelAt _ q (singletonAtlasLocal s B)) (g t)

abbrev intervalClasses (B : Marked h) := ArrowMonoid (B.base.obj (pathContext s)).marked.dg

abbrev endSend (B : Marked h) (t : I) :=
  MarkedDG.strict (B.base.map (active_endAt s t))

abbrev realizeAt (t : I) := endSend s M t ≫ d.toCylinder s

lemma realizeAt_obj {p : PathLabel h F} {x : I → Configuration D F} (g : ExtendsMarks p x) (t : I) :
    (realizeAt d s t).obj (markedFiber s M p) = (x t).boundaryLabel := by
  change (d.toCylinder s).obj ((M.base.map _).obj _) = _
  rw [markedFiber_end s M g]
  exact d.imageMark_eq_boundaryLabel s (placedDisks_nodes _)

section
variable {B : Marked h} (j : MarkedComparison B M)

abbrev SurfaceComparison (p q : PathLabel h F) : intervalClasses s B → intervalClasses s M → Prop :=
  (watch _ _).RepresentsImage p q (j.atlasMap (singletonAtlasComparisonWitness s)
      (singletonAtlas F).base)

lemma surfaceComparison_end {p q : PathLabel h F} {x y : I → Configuration D F}
    (g : ExtendsMarks p x) (f : ExtendsMarks q y)
    {a n} (e : SurfaceComparison s j p q a n)
    (t : I) :
    j.ClassRelation s (placedDisks (x t)) (placedDisks (y t))
      ((endSend s B t).monoidMap a) ((endSend s M t).monoidMap n) := by
  have b :=
    represents_family_motion (singletonAtlasComparisonWitness s) (singletonAtlas F).base _
      (active_pointMap F t) e
  rw [g t, f t] at b
  exact b

variable (x : I → Configuration D F) (v : SmoothMotion (fun t => (x t).boundaryLabel))

abbrev pathValue (l : WireTransport R h) : (x 0).span (x 1) :=
  (l (fun t => (x t).boundaryLabel) v).val

lemma surfaceComparison_stroke (p q : PathLabel h F) (g : ExtendsMarks p (fun _ => x 0))
    (f : ExtendsMarks q x)
    (a : intervalClasses s B) (k : ArrowMonoid.Represents (markedFiber s B p) (markedFiber s B q) a)
    (z : (endSend s B 0).monoidMap a = 1)
    (r : SurfaceClasses B s) (w : (endSend s B 1).monoidMap a = r) :
    ∃ n, j.ClassRelation s (placedDisks (x 0)) (placedDisks (x 1)) r n ∧
      (d.toCylinder s).monoidMap n = ArrowMonoid.tag (pathValue x v l) := by
  obtain ⟨n, e⟩ : ∃ n, SurfaceComparison s j p q a n :=
    (watch _ _).representsImage_of_read p q (j.atlasMap _ _) k
  have e₀ := surfaceComparison_end s j g f e 0
  rw [z] at e₀
  have e₁ := surfaceComparison_end s j g f e 1
  rw [w] at e₁
  have u : (endSend s M 0).monoidMap n = 1 := by
    have d := j.classRelation_one s (placedDisks (x 0))
    rw [j.classRelation_singletonAtlas] at d e₀
    exact Evaluation.RepresentsImage.unique e₀ d
  refine ⟨_, e₁, ?_⟩
  rw [← MarkedDG.comp_monoidMap]
  obtain ⟨h, rfl⟩ : ArrowMonoid.Represents (markedFiber s M p) (markedFiber s M q) n :=
    Evaluation.RepresentsImage.right e
  exact d.motion s (markedFiber s M p) (markedFiber s M q) _ v h
    (realizeAt_obj d s g) (realizeAt_obj d s f)
    (by erw [MarkedDG.comp_monoidMap, u, map_one])

end

lemma evaluatesClass_stroke
    (x : I → Configuration D F) (v : SmoothMotion (fun t => (x t).boundaryLabel))
    (p q : PathLabel h F) (g : ExtendsMarks p (fun _ => x 0)) (f : ExtendsMarks q x)
    (a : ArrowMonoid (CE h (pathContext s)).marked.dg)
    (k : ArrowMonoid.Represents (markedFiber s c.band p) (markedFiber s c.band q) a)
    (z : (MarkedDG.strict (send h (active_endAt s 0))).monoidMap a = 1)
    (r : StrandClasses s (x 0) (x 1))
    (w : (MarkedDG.strict (send h (active_endAt s 1))).monoidMap a = ArrowMonoid.tag r) :
    EvaluatesClass m d s (x 0) (x 1) r (pathValue x v l) :=
  surfaceComparison_stroke d s m x v p q g f a k z (ArrowMonoid.tag r) w

abbrev PathSpace (F : ProductChart) := SurfacePathGroupoid Topology.Prism.interval F

abbrev includePath : PathSpace F ⥤ PathGroupoid (pathContext s) :=
  pathComponent (pathContext s) (0 : Fin 1)

abbrev evaluatePaths (F : ProductChart) (t : I) : PathSpace F ⥤ F.Paths :=
  MappingGroupoid.evaluation _ (P := Topology.Prism.interval) t

abbrev evaluatePath (t : I) := motion (active_endAt s t)

lemma includePath_evaluatePath (t : I) :
    includePath s ⋙ evaluatePath s t =
      MappingGroupoid.reparametrize F.surface.X (pointMap t) ⋙ SurfaceContexts.includePath s 0 :=
  along (active_endAt s t) ((TermContext.slotMap_some_iff (endAt s t).fiber (0 : Fin 1)
        (0 : Fin 1)).mpr rfl)

lemma includePath_path (t : I) :
    includePath s ⋙ evaluatePath s t ⋙ SurfaceContexts.path s = evaluatePaths F t := by
  rw [← Functor.assoc, includePath_evaluatePath]
  exact MappingGroupoid.reparametrize_evaluation F.surface.X (pointMap t) Topology.Prism.unit.point

lemma includePath_on (t : I) :
    includePath s ⋙ evaluatePath s t = evaluatePaths F t ⋙ SurfaceContexts.constantPaths s := by
  rw [← includePath_path s t, Functor.assoc, Functor.assoc, SurfaceContexts.path_constantPaths]; rfl

lemma includePath_onto : Surjective (includePath s).obj := by
  rintro ⟨i, w⟩
  cases Subsingleton.elim (0 : Fin 1) i
  exact ⟨w, rfl⟩

lemma evaluatePath_ext (x y : PathGroupoid (pathContext s)) (e : ∀ t, (evaluatePath s t).obj x =
      (evaluatePath s t).obj y) :
    x = y := by
  obtain ⟨⟨x⟩, rfl⟩ := includePath_onto s x
  obtain ⟨⟨y⟩, rfl⟩ := includePath_onto s y
  have h (t : I) : (evaluatePaths F t).obj ⟨x⟩ = (evaluatePaths F t).obj ⟨y⟩ := by
    rw [← includePath_path s]
    exact congrArg (SurfaceContexts.path s).obj (e t)
  have r : x = y := ContinuousMap.ext fun t => congrArg (·.1) (h t)
  cases r; rfl

private lemma buoy_ext {V W : Type} (f : I → V → W)
    (inj : ∀ x y, (∀ t, f t x = f t y) → x = y)
    (x y : LabelledWord h V) (e : ∀ t, x.push (f t) = y.push (f t)) : x = y := by
  obtain ⟨x, p, _⟩ := x
  obtain ⟨y, q, _⟩ := y
  have : x = y := congrArg LabelledWord.w (e 0)
  cases this
  have : p = q := by
    funext i
    apply inj; intro t
    have h := e t
    unfold LabelledWord.push at h
    injection h with _ k
    exact congrFun k i
  cases this; rfl

abbrev Marks (x : I → Configuration D F) (w : LabelledWord h (PathSpace F)) :=
  ∀ t : I, w.push (evaluatePaths F t).obj = strandLabel (x t)

lemma push_liftedLabel {x : I → Configuration D F} {w : LabelledWord h (PathSpace F)}
    (e : PlacementComparison.Marks x w) (t : I) :
    (w.push (includePath s).obj).push (evaluatePath s t).obj = liftedLabel s (x t) := by
  rw [liftedLabel, ← e t]
  change w.push (includePath s ⋙ evaluatePath s t).obj = _
  rw [includePath_on]; rfl

lemma markedFiber_mark (c : StandardLabels h) {p : PathLabel h F} {x : I → Configuration D F}
    {w : LabelledWord h (PathSpace F)}
    (g : ExtendsMarks p x) (e : PlacementComparison.Marks x w) :
    markedFiber s c.band p = w.push (includePath s).obj := by
  refine buoy_ext _ (evaluatePath_ext s) (markedFiber s c.band p) _ (fun t => ?_)
  rw [push_liftedLabel s e]
  have h := send_obj (active_endAt s t) (markedFiber s c.band p)
  exact h.symm.trans ((markedFiber_end s c.band g t).trans (c.imageMark_eq_liftedLabel s
        (placedDisks_nodes _)))

abbrev initialPath (x : PathSpace F) : PathSpace F := ⟨ContinuousMap.const _ (x.1 (0 : I))⟩

lemma initialPath_marks {x : I → Configuration D F} {w : LabelledWord h (PathSpace F)}
    (e : PlacementComparison.Marks x w) :
    PlacementComparison.Marks (fun _ => x 0) (w.push initialPath) :=
  fun _ => e 0

private lemma full (F : ProductChart) (t : I) : (evaluatePaths F t).Full := by
  have : (evaluatePaths F t).IsEquivalence := MappingGroupoid.instRun ..
  infer_instance
attribute [local instance] full

def initialTransport (x : PathSpace F) : initialPath x ⟶ x :=
  (evaluatePaths F 0).preimage (𝟙 ((evaluatePaths F 0).obj x))

lemma initialTransport_zero (x : PathSpace F) :
    (evaluatePaths F 0).map (initialTransport x) = 𝟙 ((evaluatePaths F 0).obj x) :=
  (evaluatePaths F 0).map_preimage (X := initialPath x) _

def tug (F : ProductChart) : evaluatePaths F 0 ⟶ evaluatePaths F 1 :=
  MappingGroupoid.pathNatIso F.surface.X (P := Topology.Prism.interval) (p := (0 : I))
    (q := (1 : I))
    ⟨⟨fun t => t, continuous_id⟩, rfl, rfl⟩

lemma initialTransport_one (x : PathSpace F) :
    (evaluatePaths F 1).map (initialTransport x) = (tug F).app x := by
  have e : (tug F).app (initialPath x) = 𝟙 ((evaluatePaths F 0).obj (initialPath x)) := rfl
  have h := (tug F).naturality (initialTransport x)
  erw [e, initialTransport_zero, Category.id_comp, Category.id_comp] at h
  exact h.symm

def initialPlacement (w : LabelledWord h (PathSpace F)) :
    Homology h ((w.push initialPath).push (includePath s).obj) (w.push (includePath s).obj) :=
  MatrixEvaluation.transportClass (X := SurfaceContexts.pathGroupoids.presentedGroupoid
      (pathContext s)) (f := (includePath s).obj ∘ initialPath)
    (g := (includePath s).obj) w (fun i => (includePath s).map (initialTransport i))

abbrev transportAt (ρ : LocalSystem F.surface.X) (t : I) (x : PathSpace F) :=
  (representation ρ).transport ((evaluatePaths F t).map (initialTransport x))

lemma initialPlacement_evaluation (w : LabelledWord h (PathSpace F)) (ρ) (t : I) :
    evalClass h ((pathRepresentation s ρ).pull (evaluatePath s t)) (initialPlacement s w) =
      w.gaugeMatrix (transportAt ρ t) := by
  have e :=
    evalClass_transportClass (X := SurfaceContexts.pathGroupoids.presentedGroupoid (pathContext s))
      (f := (includePath s).obj ∘ initialPath)
    (g := (includePath s).obj) w (fun i => (includePath s).map (initialTransport i)) ((pathRepresentation s ρ).pull (evaluatePath s t))
  have q : (((pathRepresentation s ρ).pull (evaluatePath s t)).pull (includePath s)) =
      (representation ρ).pull (evaluatePaths F t) := by
    rw [pathRepresentation, ← Holonomy.pull_comp, ← Holonomy.pull_comp, Functor.assoc,
        includePath_path]
  have b := congrArg (fun l => w.gaugeMatrix (fun x => l.transport (initialTransport x))) q
  exact e.trans b

variable {x : I → Configuration D F} {w : LabelledWord h (PathSpace F)}

lemma Marks.word (e : PlacementComparison.Marks x w) (t : I) : w.w = (x t).word :=
  congrArg LabelledWord.w (e t)

lemma initialPlacement_evaluateRepresentation (e : PlacementComparison.Marks x w) (t : I) :
    ∃ r : StrandClasses s (x 0) (x t),
      MapsToClass (send h (active_endAt s t)) (initialPlacement s w) r ∧
      ∀ ρ, evaluateRepresentation s ρ (x 0) (x t) r =
        castMatrix (e.word 0) (e.word t) (w.gaugeMatrix (transportAt ρ t)) := by
  have a := push_liftedLabel s (initialPath_marks e) t
  have b := push_liftedLabel s e t
  obtain ⟨r, q⟩ := send_tracks (active_endAt s t) a b (initialPlacement s w)
  refine ⟨r, q, fun ρ => ?_⟩
  have f := send_evaluation (active_endAt s t) (pathRepresentation s ρ) a b q
  exact f.trans (congrArg (castMatrix (e.word 0) (e.word t)) (initialPlacement_evaluation s w ρ t))

private lemma castMatrix_one {a b : Word h} (e : a = b) :
    castMatrix e e 1 = 1 := by cases e; rfl

lemma initialPlacement_start (e : PlacementComparison.Marks x w) :
    (MarkedDG.strict (send h (active_endAt s 0))).monoidMap (ArrowMonoid.tag
        (initialPlacement s w)) = 1 := by
  obtain ⟨r, q, f⟩ := initialPlacement_evaluateRepresentation s e 0
  have a : r = (CE h (SurfaceContexts.singleContext s)).marked.dg.one (liftedLabel s (x 0)) := by
    apply evaluateRepresentation_ext s (x 0) (x 0)
    intro ρ
    have z : transportAt ρ 0 = 1 := by
      funext x
      unfold transportAt
      erw [initialTransport_zero, Holonomy.id]; rfl
    rw [f, z, LabelledWord.gaugeMatrix_one, castMatrix_one]
    exact (evalClass_one h (pathRepresentation s ρ) (liftedLabel s (x 0))).symm
  erw [q, a, ArrowMonoid.tag_one]

include s in
lemma evaluateClass_stroke (e : PlacementComparison.Marks x w) (g : ∃ p, ExtendsMarks p x)
    (v : SmoothMotion (fun t => (x t).boundaryLabel)) (ρ) :
    evaluateClass m d ρ (x 0) (x 1) (pathValue x v l) =
      castMatrix (e.word 0) (e.word 1) (w.gaugeMatrix (transportAt ρ 1)) := by
  obtain ⟨r, a, h⟩ := initialPlacement_evaluateRepresentation s e 1
  obtain ⟨q, f⟩ := g
  obtain ⟨p, k⟩ := extendsMarks_const (x 0)
  refine Eq.trans ?_ (h ρ)
  apply evaluateClass_evaluatesClass
  exact evaluatesClass_stroke m d s x v p q k f (ArrowMonoid.tag (initialPlacement s w))
    (read_tag (CE _ (pathContext s)).marked (initialPlacement s w)
      (markedFiber_mark s c k (initialPath_marks e)) (markedFiber_mark s c f e))
    (initialPlacement_start s e) r a

def centerPath {p : I → DirectEmbedding F G} (a : SmoothFamilyOn (vec ℝ) p) (x : F.Paths) :
    PathSpace G :=
  ⟨⟨fun t => (p t).base x.1, a.path x.1⟩⟩

def pathMark {p : I → DirectEmbedding F G} (a : SmoothFamilyOn (vec ℝ) p) (x : Configuration D F) :=
  (strandLabel x).push (centerPath a)

lemma marks_shift {p : I → DirectEmbedding F G} (a : SmoothFamilyOn (vec ℝ) p)
    (x : Configuration D F) :
    PlacementComparison.Marks (fun t => x.pushforward (p t)) (pathMark a x) :=
  fun _ => rfl

lemma transportAt_thread {p : I → DirectEmbedding F G} (a : SmoothFamilyOn (vec ℝ) p)
    (x : Configuration D F) (ρ) (i) :
    transportAt ρ 1 ((pathMark a x).label i) =
      ρ.transport ⟦route a (x.centers i)⟧ := by
  unfold transportAt
  erw [initialTransport_one]
  rfl

lemma motion_shift (g : G.Decomposable) (p : I → DirectEmbedding F G) (a : SmoothFamilyOn (vec ℝ) p)
    (ρ) (x : Configuration D F) (v) :
    evaluateClass m d ρ (x.pushforward (p 0)) (x.pushforward (p 1))
      (l (fun t => (x.pushforward (p t)).boundaryLabel) v).val =
        tensorMatrix x.word (fun i => ρ.transport ⟦route a (x.centers i)⟧) :=
  (evaluateClass_stroke m d g (marks_shift a x) (extendsMarks_shift x p a) v ρ).trans
    ((move_eq_walk (pathMark a x) (transportAt ρ 1)).trans
      (congrArg (tensorMatrix x.word) (funext (transportAt_thread a x ρ))))

section
variable (p : I → SplitDirectEmbedding F G J)
    (a : SmoothFamilyOn (vec ℝ) (fun t => (p t).l))
    (b : SmoothFamilyOn (vec ℝ) (fun t => (p t).r))

lemma marks_join (x : Configuration D F) (y : Configuration D G) :
    PlacementComparison.Marks (fun t => x.join (p t) y) ((pathMark a x).append (pathMark b y)) := by
  intro t
  rw [LabelledWord.push_append, marks_shift, marks_shift, strandLabel_join]

lemma motion_join (j : J.Decomposable)
    (ρ) (x : Configuration D F) (y : Configuration D G) (v) :
    evaluateClass m d ρ (x.join (p 0) y) (x.join (p 1) y)
      (l (fun t => (x.join (p t) y).boundaryLabel) v).val =
        tensorMatrix (x.word.append y.word)
          (Fin.append (fun i => ρ.transport ⟦route a (x.centers i)⟧)
            (fun i => ρ.transport ⟦route b (y.centers i)⟧)) := by
  have e := evaluateClass_stroke m d j (marks_join p a b x y)
    (extendsMarks_join x y p a b) v ρ
  refine e.trans ((move_eq_walk ((pathMark a x).append (pathMark b y)) (transportAt ρ 1)).trans
    (congrArg (tensorMatrix (x.word.append y.word)) ?_))
  funext i
  change Fin (x.word.n + y.word.n) at i
  change transportAt ρ 1 (Fin.append (m := x.word.n) (n := y.word.n)
    (pathMark a x).label (pathMark b y).label i) = _
  cases i using Fin.addCases
  · erw [Fin.append_left, Fin.append_left, transportAt_thread]
  · erw [Fin.append_right, Fin.append_right, transportAt_thread]

end

theorem reader_step (e : WordFormula m d) : MotionCompatible (reader m d e) l where
  shift _ g p a := motion_shift m d g p a
  join _ _ j p a b := motion_join m d p a b j

end Holonomy.PlacementComparison

end

end OAI.Geometry.ExoticSphere
