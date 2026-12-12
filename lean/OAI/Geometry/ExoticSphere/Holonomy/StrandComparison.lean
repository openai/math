import OAI.CategoryTheory.GroupoidCoefficients.MatrixEvaluation
import OAI.Geometry.ExoticSphere.Holonomy.PlacementComparison
import OAI.Geometry.ExoticSphere.Holonomy.WordPartitions

/-!
The map on morphism classes of placed strands is matched with the disk and surface comparisons.
-/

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
variable {h : PhaseMode} {A : Atlas} {R : PhasedCategories} {b : CylinderOps} {F G : ProductChart}
  {D : AnnularModelAt R b models h}

abbrev PathGroupoid (x : SurfaceContexts) := (SurfaceContexts.pathGroupoids.presentedGroupoid x).V

def center (s : DiskWords h) (i : s.Pos) : PathGroupoid (diskTuple h s) :=
  ⟨i, (MappingGroupoid.constantFunctor Topology.Prism.unit disk.surface.X).obj ⟨(0, 0)⟩⟩

structure StandardLabels (h : PhaseMode) where
  mark : (s : DiskWords h) → LabelledWord h (PathGroupoid (diskTuple h s))
  centered : ∀ s, DiskWords.PlacedWordPattern s s.direct (center s) (mark s)

abbrev StandardLabels.band (c : StandardLabels h) : Marked h :=
  MarkedDiagram.mk (SurfaceContexts.framePaths h) c.mark

private theorem signed_sum_zero {x : DiskLabel h F} (p : Generated D x) :
    h = .lifted → ∀ g : F.surface.X → ℤ, ∑ i, chargeSign (x.word.sign i) * g (x.centers i) = 0 := by
  induction p with
  | vac F => exact (LabelledWord.empty (V := F.surface.X) (h := h)).balance
  | ofWord w => exact (LabelledWord.point w ((0,0) : disk.surface.X)).balance
  | pushforward p _ ih => exact fun h g => ih h (g ∘ p.base)
  | @join _ _ _ p x y _ _ hx hy =>
    exact (LabelledWord.append ((LabelledWord.mk _ _ hx).push p.l.base)
      ((LabelledWord.mk _ _ hy).push p.r.base)).balance

def strandLabel (x : Configuration D F) : LabelledWord h F.Paths :=
  (LabelledWord.mk _ _ (signed_sum_zero x.generated)).push (fun x => ⟨x⟩)

def liftedLabel (s : F.Decomposable) (x : Configuration D F) :
    LabelledWord h (SurfaceContexts.pathFiber s).V :=
  (strandLabel x).push (SurfaceContexts.constantPaths s).obj

def representation {T : Type} [TopologicalSpace T] (ρ : LocalSystem T) :
    CategoryTheory.GroupoidCoefficients.Holonomy (FundamentalGroupoid T) where
  transport f := ρ.transport f
  id x := ρ.transport_id x.1
  comp f g := ρ.transport_comp f g

def pathRepresentation (s : F.Decomposable) (ρ : LocalSystem F.surface.X) :
    CategoryTheory.GroupoidCoefficients.Holonomy (SurfaceContexts.pathFiber s).V :=
  (representation ρ).pull (SurfaceContexts.path s)

abbrev StrandClasses (s : F.Decomposable) (x y : Configuration D F) :=
  Homology h (liftedLabel s x) (liftedLabel s y)

variable {c : StandardLabels h} {M : Marked h} {l : WireTransport R h}
  (m : MarkedComparison c.band M) (d : SurfaceRealization M D l)

/-- Graph of induced map β on disk. -/
def DiskAgreement (g t : PlacedDisks h disk)
    (x y : Configuration D disk) (v : StrandClasses disk_decomposable x y) (u : x.span y) : Prop :=
  ∃ n, (MarkedDiagram.watch (diskWordContext h) diskMarking.one).RepresentsImage
      g.spotDisk t.spotDisk m.diskMap (ArrowMonoid.tag v) n ∧
    (d.toCylinder disk_decomposable).monoidMap n = ArrowMonoid.tag u

def AtlasAgreement (s : A.Decomposable) (k : A.Key) (i : A.withDisk.Label)
    (g t : PlacedDisks h (A.withDisk.productChart i))
    (x y : Configuration D (A.withDisk.productChart i)) (v : StrandClasses (s.withDisk i) x y)
      (u : x.span y) : Prop :=
  ∃ n, (MarkedDiagram.watch _ (AtlasContexts.singleContext A.withDisk i)).RepresentsImage
      (g.spotWide k i) (t.spotWide k i) (m.atlasMap s k) (ArrowMonoid.tag v) n ∧
    (d.toCylinder (s.withDisk i)).monoidMap n = ArrowMonoid.tag u

def WordFormula : Prop :=
  ∀ (w z : Word h) (g t : PlacedDisks h disk),
    g.nodes = (Configuration.ofWord D w).nodes →
    t.nodes = (Configuration.ofWord D z).nodes →
    ∀ v u, DiskAgreement m d g t (.ofWord D w) (.ofWord D z) v u →
      D.matrices.map u = evalClass h (Holonomy.null _) v

structure ReadsComparison (r : HolonomyReader D) : Prop where
  disk (ρ : LocalSystem disk.surface.X) (g t : PlacedDisks h disk) (x y : Configuration D disk)
    (a : g.nodes = x.nodes) (b : t.nodes = y.nodes) (v u) :
    DiskAgreement m d g t x y v u →
    r.read ρ x y u = evalClass h (pathRepresentation disk_decomposable ρ) v
  wide {A : Atlas} (s : A.Decomposable) (k : A.Key) (i : A.withDisk.Label)
    (ρ) (g t : PlacedDisks h (A.withDisk.productChart i)) (x y : Configuration D (A.withDisk.productChart i))
    (a : g.nodes = x.nodes) (b : t.nodes = y.nodes) (v u) :
    AtlasAgreement m d s k i g t x y v u →
    r.read ρ x y u = evalClass h (pathRepresentation (s.withDisk i) ρ) v

end Holonomy.PlacementComparison

end

end OAI.Geometry.ExoticSphere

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
variable {h : PhaseMode} {A : Atlas} {R : PhasedCategories} {b : CylinderOps} {F G : ProductChart}
  {D : AnnularModelAt R b models h}

open MarkedDiagram

abbrev WordPattern (g : PlacedDisks h F) (x : Configuration D F) :=
  g.words.PlacedWordPattern g.words.direct (fun i => ⟨(g.placedWord i).center⟩) (strandLabel x)

namespace WordPattern

def vac (D : AnnularModelAt R b models h) (F : ProductChart) :
    WordPattern (.empty h F) (.vac D F) := by
  have e : strandLabel (.vac D F) = LabelledWord.empty := LabelledWord.eq_empty rfl
  unfold WordPattern
  rw [e]
  exact DiskWords.emptyPattern ..

def ofWord (D : AnnularModelAt R b models h) (w : nonemptyWord h) :
    WordPattern (.ofWord w) (.ofWord D w.val) :=
  DiskWords.singletonPattern w _

def pushforward {g : PlacedDisks h F} {x : Configuration D F} (p : DirectEmbedding F G)
    (a : WordPattern g x) :
    WordPattern (g.pushforward p) (x.pushforward p) :=
  DiskWords.PlacedWordPattern.push a (fun x : F.Paths => (⟨p.base x.1⟩ : G.Paths))

end WordPattern

abbrev MatrixIndex {V : Type} (s : DiskWords h) :=
  s.PlacedWordPattern (V := V) s.direct

def matrixIndexAppend {V : Type} {s t : DiskWords h} {l : s.Pos → V} {r : t.Pos → V}
    {x y : LabelledWord h V} (a : MatrixIndex s l x) (b : MatrixIndex t r y) :
    MatrixIndex (s.append t) (Fin.append l r) (x.append y) := by
  apply DiskWords.appendPattern
  · rw [show Fin.append l r ∘ (s.inclLeft t).index = l from funext (Fin.append_left l r)]
    exact a
  · rw [show Fin.append l r ∘ (s.inclRight t).index = r from funext (Fin.append_right l r)]
    exact b

lemma strandLabel_join {J : ProductChart} (p : SplitDirectEmbedding F G J) (x : Configuration D F)
    (y : Configuration D G) :
    strandLabel (x.join p y) = (strandLabel (x.pushforward p.l)).append
      (strandLabel (y.pushforward p.r)) :=
  LabelledWord.push_append
    ((strandLabel (x.pushforward p.l)).push (fun x => x.1))
    ((strandLabel (y.pushforward p.r)).push (fun x => x.1))
    (fun x => (⟨x⟩ : J.Paths))

def WordPattern.join {g : PlacedDisks h F} {t : PlacedDisks h G} {x : Configuration D F}
    {y : Configuration D G}
    {J : ProductChart} (p : SplitDirectEmbedding F G J) (a : WordPattern g x)
      (b : WordPattern t y) :
    WordPattern (g.join p t) (x.join p y) := by
  have e :
      strandLabel (x.join p y) = (strandLabel (x.pushforward p.l)).append
        (strandLabel (y.pushforward p.r)) :=
    strandLabel_join ..
  have d : (fun i => (⟨((g.join p t).placedWord i).center⟩ : J.Paths)) =
      Fin.append (m := g.words.n) (n := t.words.n)
        (fun i => ⟨((g.pushforward p.l).placedWord i).center⟩)
        (fun i => ⟨((t.pushforward p.r).placedWord i).center⟩) := by
    funext i
    change Fin (g.words.n+t.words.n) at i
    cases i using Fin.addCases <;>
      simp only [PlacedDisks.join, PlacedWord.center, Fin.append_left, Fin.append_right]
  unfold WordPattern
  rw [e, d]
  exact matrixIndexAppend (a.pushforward p.l) (b.pushforward p.r)

private lemma fold_aux (x : Configuration D F) : Nonempty (WordPattern (placedDisks x) x) := by
  obtain ⟨x, h⟩ := x
  induction h with
  | vac =>
    change Nonempty (WordPattern (placedDisks (.vac ..)) _)
    rw [placedDisks_eq (g := .empty ..) rfl]
    exact ⟨WordPattern.vac ..⟩
  | ofWord w =>
    change Nonempty (WordPattern (placedDisks (.ofWord D w)) (.ofWord D w))
    by_cases e : w.n = 0
    · rw [diskLabel_n e, Configuration.seed_diskLabel, placedDisks_eq (g := .empty ..) rfl]
      exact ⟨WordPattern.vac ..⟩
    · rw [placedDisks_eq (g := .ofWord ⟨w, e⟩) (by rw [Configuration.nodes_seed, ite_eq_right e]; rfl)]
      exact ⟨WordPattern.ofWord ..⟩
  | @pushforward _ _ p x hx ih =>
    change Nonempty (WordPattern (placedDisks (.pushforward p ⟨x, hx⟩)) _)
    rw [placedDisks_shift]
    exact ⟨WordPattern.pushforward p ih.some⟩
  | @join _ _ _ p x y hx hy i j =>
    change Nonempty (WordPattern (placedDisks (.join p ⟨x, hx⟩ ⟨y, hy⟩)) _)
    rw [placedDisks_join]
    exact ⟨WordPattern.join p i.some j.some⟩

def fold (g : PlacedDisks h F) (x : Configuration D F) (e : g.nodes = x.nodes) : WordPattern g x :=
  (placedDisks_eq e) ▸ (fold_aux x).some

abbrev CE (h : PhaseMode) (x : SurfaceContexts) := (SurfaceContexts.framePaths h).obj x

abbrev motion {x y : SurfaceContexts} {f : x ⟶ y} (hf : Active f) :=
  SurfaceContexts.pathGroupoids.forwardMap hf

abbrev send (h : PhaseMode) {x y : SurfaceContexts} {f : x ⟶ y} (hf : Active f) :
    CE h x ⟶ CE h y :=
  (SurfaceContexts.framePaths h).map hf

lemma send_obj {x y : SurfaceContexts} {f : x ⟶ y} (hf : Active f)
    (p : LabelledWord h (PathGroupoid x)) :
    (send h hf).obj p = p.push (motion hf).obj := by
  have e := MatrixEvaluation.shift_eq h SurfaceContexts.pathGroupoids (NowhereZero.none _) hf
  exact congrArg (fun k => k.obj p) e

lemma motion_obj {x y : SurfaceContexts} {f : x ⟶ y} (hf : Active f)
    {i j} (e : slotMap f i = some j) (p : x.surfacePathGroupoid i) :
    (motion hf).obj ⟨i, p⟩ = ⟨j, (SurfaceContexts.pushPath f e).obj p⟩ :=
  congrArg (fun k => k.obj p) (SurfaceContexts.slotGroupoids.activeTransport_input hf e)

lemma motion_center (g : PlacedDisks h F) (s : F.Decomposable) (i : g.words.Pos) :
    (motion (g.active s)).obj (center g.words i) = (SurfaceContexts.constantPaths s).obj
      ⟨(g.placedWord i).center⟩ := by
  obtain ⟨j, e⟩ := (g.active s) i
  cases Subsingleton.elim (0 : Fin 1) j
  exact motion_obj (g.active s) e ((MappingGroupoid.constantFunctor Topology.Prism.unit
        disk.surface.X).obj ⟨(0, 0)⟩)

namespace StandardLabels

theorem mark_maps_to (c : StandardLabels h) {y : SurfaceContexts} {s : DiskWords h}
    {f : diskTuple h s ⟶ y} (hf : Active f)
    {loc : s.Pos → PathGroupoid y} {p : LabelledWord h (PathGroupoid y)}
    (a : MatrixIndex s loc p)
    (e : ∀ i, (motion hf).obj (center s i) = loc i) :
    (send h hf).obj (c.mark s) = p := by
  rw [send_obj]
  have eq : (motion hf).obj ∘ center s = loc := funext e
  subst loc
  exact ((c.centered s).push _).agree a

theorem imageMark_eq_liftedLabel (c : StandardLabels h) (s : F.Decomposable) {g : PlacedDisks h F}
    {x : Configuration D F}
    (e : g.nodes = x.nodes) : g.imageMark s c.band = liftedLabel s x :=
  c.mark_maps_to (g.active s) ((PlacementComparison.fold g x e).push
      (SurfaceContexts.constantPaths s).obj) (motion_center g s)

end StandardLabels

end Holonomy.PlacementComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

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
variable {h : PhaseMode} {A : Atlas} {R : PhasedCategories} {b : CylinderOps} {F G : ProductChart}
  {D : AnnularModelAt R b models h}

open MarkedDiagram

variable {c : StandardLabels h} {M : Marked h} {l : WireTransport R h}
  (m : MarkedComparison c.band M) (d : SurfaceRealization M D l)

abbrev strandComplex (s : F.Decomposable) (x y : Configuration D F) :=
  (CE h (SurfaceContexts.singleContext s)).marked.dg.homComplex (liftedLabel s x) (liftedLabel s y)

abbrev bar (x y : Configuration D F) :=
  (R.emptyBoundaryCategory h _).homComplex x.boundaryLabel y.boundaryLabel

def EvaluatesClass (s : F.Decomposable) (x y : Configuration D F) (v : StrandClasses s x y)
    (u : x.span y) :
    Prop :=
  ∃ n, m.ClassRelation s (placedDisks x) (placedDisks y) (ArrowMonoid.tag v) n ∧
    (d.toCylinder s).monoidMap n = ArrowMonoid.tag u

section Fit
variable {P Q T : Cochain}

lemma DegreeBound.transport (s : DegreeBound P) (f : Morita.CohomologyMap P Q) (hf : Bijective f) :
    DegreeBound Q := by
  intro u i h n
  obtain ⟨v, rfl⟩ := hf.2 u
  exact s _ (f.reflects_degree hf.1 h)
    (fun e => n ((congrArg f e).trans (map_zero f)))

lemma DegreeZeroComparison.post {f : Morita.CohomologyMap P Q} (fit : DegreeZeroComparison f)
    (g : Morita.CohomologyMap Q T) (bg : Bijective g) :
    DegreeZeroComparison (g.comp f) := by
  refine ⟨?_, fit.degreeBound.transport g bg⟩
  have z : Set.BijOn g {u | Morita.Homogeneous 0 u} {u | Morita.Homogeneous 0 u} :=
    ⟨fun _ h => g.map_degree h, bg.1.injOn, by
      intro u h
      obtain ⟨v, rfl⟩ := bg.2 u
      exact ⟨v, g.reflects_degree bg.1 h, rfl⟩⟩
  exact z.comp fit.bij

end Fit

private lemma reindex {X Y Z : MarkedDG} {i j : X.Obj} {k l : Y.Obj}
    (f : Morita.CohomologyMap (X.dg.homComplex i j) (Y.dg.homComplex k l))
      (h : DegreeZeroComparison f) (g : Y ⟶ Z) (e : MarkedDG.QuasiFullyFaithful g)
    {a b c d} (hi : i = a) (hj : j = b) (hk : g.obj k = c) (hl : g.obj l = d) :
    ∃ p : Morita.CohomologyMap (X.dg.homComplex a b) (Z.dg.homComplex c d), DegreeZeroComparison p ∧
      ∀ v u, (∃ n, (∃ w, ArrowMonoid.tag w = ArrowMonoid.tag v ∧ ArrowMonoid.tag (f w) = n) ∧
        g.monoidMap n = ArrowMonoid.tag u) ↔ p v = u := by
  subst a b c d
  refine ⟨_, h.post g.map (e _ _), fun v u => ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨w, d, rfl⟩, eq⟩
    cases ArrowMonoid.tag_inj d
    rw [g.monoidMap_tag] at eq
    exact ArrowMonoid.tag_inj eq
  · rintro rfl
    exact ⟨_, ⟨_, rfl, rfl⟩, g.monoidMap_tag _⟩

private lemma strandClasses_degreeZeroComparison (s : F.Decomposable) (x y : Configuration D F) :
    ∃ p : Morita.CohomologyMap (strandComplex s x y) (bar x y), DegreeZeroComparison p ∧ ∀ v u,
      EvaluatesClass m d s x y v u ↔ p v = u :=
  reindex (X := (SurfaceDiagram c.band s).marked)
    (m.surfaceMap s (placedDisks x) (placedDisks y)) (m.surfaceMap_degreeZeroComparison ..)
    (d.toCylinder s) (d.ff s)
    (c.imageMark_eq_liftedLabel s (placedDisks_nodes x)) (c.imageMark_eq_liftedLabel s (placedDisks_nodes y))
    (d.imageMark_eq_boundaryLabel s (placedDisks_nodes x)) (d.imageMark_eq_boundaryLabel s (placedDisks_nodes y))

def comparisonWitness (s : F.Decomposable) (x y : Configuration D F) :
    Morita.CohomologyMap (strandComplex s x y) (bar x y) :=
  (strandClasses_degreeZeroComparison m d s x y).choose

lemma comparisonWitness_degreeZeroComparison (s : F.Decomposable) (x y : Configuration D F) :
    DegreeZeroComparison (comparisonWitness m d s x y) :=
  (strandClasses_degreeZeroComparison m d s x y).choose_spec.1

lemma evaluatesClass_iff (s : F.Decomposable) (x y : Configuration D F) (v u) :
    EvaluatesClass m d s x y v u ↔ comparisonWitness m d s x y v = u :=
  (strandClasses_degreeZeroComparison m d s x y).choose_spec.2 v u

lemma evaluatesClass (s : F.Decomposable) (x y : Configuration D F) (v) :
    EvaluatesClass m d s x y v (comparisonWitness m d s x y v) :=
  (evaluatesClass_iff ..).mpr rfl

lemma evaluatesClass_diskAgreement {g t : PlacedDisks h disk} {x y : Configuration D disk}
    (i : g.nodes = x.nodes) (j : t.nodes = y.nodes) (v u) :
    EvaluatesClass m d disk_decomposable x y v u ↔ DiskAgreement m d g t x y v u := by
  simp only [EvaluatesClass, placedDisks_eq i, placedDisks_eq j, m.classRelation_includeDirect]; rfl

lemma evaluatesClass_atlasAgreement (s : A.Decomposable) (k : A.Key) (i : A.withDisk.Label)
    {g t : PlacedDisks h (A.withDisk.productChart i)} {x y : Configuration D
        (A.withDisk.productChart i)}
    (a : g.nodes = x.nodes) (b : t.nodes = y.nodes) (v u) :
    EvaluatesClass m d (s.withDisk i) x y v u ↔ AtlasAgreement m d s k i g t x y v u := by
  simp only [EvaluatesClass, placedDisks_eq a, placedDisks_eq b, m.classRelation_atlasRelation s k i]; rfl

lemma comparisonWitness_one (s : F.Decomposable) (x : Configuration D F) :
    comparisonWitness m d s x x ((CE h _).marked.dg.one (liftedLabel s x)) =
      (R.emptyBoundaryCategory h _).one x.boundaryLabel := by
  rw [← evaluatesClass_iff]
  unfold EvaluatesClass
  erw [ArrowMonoid.tag_one, ArrowMonoid.tag_one]
  exact ⟨1, m.classRelation_one .., map_one _⟩

lemma comparisonWitness_mul (s : F.Decomposable) (x y z : Configuration D F)
    (w : StrandClasses s y z) (v : StrandClasses s x y) :
    comparisonWitness m d s x z (w ⋄ v) = comparisonWitness m d s y z w ⋄ comparisonWitness m d s x
      y v := by
  rw [← evaluatesClass_iff]
  obtain ⟨a, e, f⟩ := evaluatesClass m d s x y v
  obtain ⟨b, g, h⟩ := evaluatesClass m d s y z w
  refine ⟨a * b, ?_, ?_⟩
  · erw [ArrowMonoid.tag_mul]
    exact m.classRelation_mul s e g
  · erw [map_mul, f, h, ArrowMonoid.tag_mul]

variable {m d}

lemma EvaluatesClass.leg {s : F.Decomposable} (t : G.Decomposable) (p : DirectEmbedding F G)
    {x y : Configuration D F}
    {v u} (e : EvaluatesClass m d s x y v u)
    {w : StrandClasses t (x.pushforward p) (y.pushforward p)}
    (q : MapsToClass (send h (SurfaceContexts.active_placement s t p.toFiberEmbedding)) v w) :
    EvaluatesClass m d t (x.pushforward p) (y.pushforward p) w
      ((R.one (p.unaryOperation R h)).mapCohomology u) := by
  obtain ⟨a, f, g⟩ := e
  refine ⟨(legMap M s t p).monoidMap a, ?_, ?_⟩
  · rw [placedDisks_shift, placedDisks_shift]
    erw [← q]
    exact m.classRelation_leg s t p _ _ f
  · erw [← MarkedDG.comp_monoidMap, d.unary s t p, MarkedDG.comp_monoidMap, g,
        MarkedDG.Hom.monoidMap_tag]
    rfl

variable (m d)

lemma evaluatesClass_onto (s : F.Decomposable) (x y : Configuration D F) (u : x.span y)
    (g : Morita.Homogeneous 0 u) :
    ∃ v, EvaluatesClass m d s x y v u := by
  obtain ⟨v, _, a⟩ := (comparisonWitness_degreeZeroComparison m d s x y).bij.surjOn g
  exact ⟨v, (evaluatesClass_iff ..).mpr a⟩

lemma ReadsComparison.comparisonWitness {r : HolonomyReader D} (harmony : ReadsComparison m d r)
    (s : F.Decomposable) (ρ) (x y : Configuration D F) (v u) (e : EvaluatesClass m d s x y v u) :
    r.read ρ x y u = evalClass _ (pathRepresentation s ρ) v :=
  harmony.wide (A := singletonAtlas F) (fun _ => s) (singletonAtlas F).base
    ((singletonAtlas F).send ()) ρ
    _ _ x y (placedDisks_nodes x) (placedDisks_nodes y) v u
    ((evaluatesClass_atlasAgreement m d _ _ _ (placedDisks_nodes x) (placedDisks_nodes y) ..).mp e)

abbrev surfaceEvaluation (h : PhaseMode) (k : A.Key) (i : A.withDisk.Label) :=
  watch (diskWordContextWide h k) (AtlasContexts.singleContext A.withDisk i)

private lemma vacancy' {r : HolonomyReader D} (harmony : ReadsComparison m d r)
    (s : A.Decomposable) (k : A.Key) (i : A.withDisk.Label) (ρ)
    {x : LabelledWord h (SurfaceContexts.pathFiber (s.withDisk i)).V}
    (e : liftedLabel (s.withDisk i) (.vac D _) = x)
    (v : Homology h x x)
    (u : (R.emptyBoundaryCategory h (A.withDisk.productChart i).cylinder).cohomHom emptyTangle
        emptyTangle)
    {a : SurfaceClasses M (s.withDisk i)}
    (p : (surfaceEvaluation h k i).RepresentsImage (vacant _ _) (vacant _ _) (m.atlasMap s k)
        (ArrowMonoid.tag v) a)
    (q : (d.toCylinder (s.withDisk i)).monoidMap a = ArrowMonoid.tag u) :
    castMatrix (congrArg LabelledWord.w e) (congrArg LabelledWord.w e)
      (r.read ρ (.vac D (A.withDisk.productChart i)) (.vac D _) u) =
      evalClass h (pathRepresentation (s.withDisk i) ρ) v := by
  cases e
  have c := (m.atlasMap_vacuum s k i).symm
  exact harmony.wide s k i ρ (.empty ..) (.empty ..) (.vac ..) (.vac ..) rfl rfl v u
    ⟨_, p.transport_endpoints c c, q⟩

lemma ReadsComparison.read_vacuum {r : HolonomyReader D} (harmony : ReadsComparison m d r)
    (s : A.Decomposable) (k : A.Key) (i : A.withDisk.Label) (ρ)
    (v : Homology h (X := SurfaceContexts.pathFiber (s.withDisk i)) .empty .empty)
    (u : (R.emptyBoundaryCategory h (A.withDisk.productChart i).cylinder).cohomHom emptyTangle
        emptyTangle)
    {a : SurfaceClasses M (s.withDisk i)}
    (p : (surfaceEvaluation h k i).RepresentsImage (vacant _ _) (vacant _ _) (m.atlasMap s k)
        (ArrowMonoid.tag v) a)
    (q : (d.toCylinder (s.withDisk i)).monoidMap a = ArrowMonoid.tag u) :
    r.read ρ (.vac D (A.withDisk.productChart i)) (.vac D _) u =
      evalClass h (pathRepresentation (s.withDisk i) ρ) v :=
  vacancy' m d harmony s k i ρ (LabelledWord.eq_empty rfl) v u p q

end Holonomy.PlacementComparison

end

end OAI.Geometry.ExoticSphere
