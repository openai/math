import OAI.Geometry.ExoticSphere.Holonomy.MotionAndErasure
import OAI.Geometry.ExoticSphere.Holonomy.PlacedLabels

/-!
A comparison on marked words induces a comparison on configurations of placed disks, independent of
the chosen atlas.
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

abbrev Marked (h : PhaseMode) := MarkedDiagram (diskTuple h)

variable {h : PhaseMode} {R : PhasedCategories} {b : CylinderOps} {F G : ProductChart}

structure PlacedDisks (h : PhaseMode) (F : ProductChart) where
  words : DiskWords h
  directEmbedding : words.Pos → DirectEmbedding disk F
  disjointImages : Pairwise fun i j => Disjoint (range (directEmbedding i).base) (range (directEmbedding j).base)

namespace PlacedDisks

variable (g : PlacedDisks h F)

abbrev placedWord (i : g.words.Pos) : PlacedWord h F := ⟨(g.words.word i).val, g.directEmbedding i⟩

abbrev nodes := List.ofFn g.placedWord

abbrev disjointFamily (gust) :
    DisjointFamily Topology.Prism.unit gust (fun _ : g.words.Pos => disk) F :=
  DisjointFamily.full (fun i => EmbeddingFamily.fix _ (g.directEmbedding i))
    (fun _ _ h _ => g.disjointImages h)
    (fun i _ => (g.directEmbedding i).direct)

abbrev place (s : F.Decomposable) : diskTuple h g.words ⟶ SurfaceContexts.singleContext s :=
  ⟨Quiver.Hom.op (𝟙 _), fun _ => g.disjointFamily true,
    fun _ _ _ _ _ => Subsingleton.elim ..⟩

lemma active (s : F.Decomposable) : Active (g.place s) :=
  (TermContext.active_iff (g.place s).fiber).mpr fun _ => ⟨(0 : Fin 1), trivial⟩

abbrev imageMark (s : F.Decomposable) (M : Marked h) :
    (M.base.obj (SurfaceContexts.singleContext s)).Obj :=
  (M.base.map (g.active s)).obj (M.label g.words)

structure Realizes (D : AnnularModelAt R b models h)
    (w : PhasedTangle (nil h F.cylinder)) : Prop where
  restrictsTo : ∀ i, RestrictsTo (g.directEmbedding i) (D.words.obj (g.words.word i).val) w
  covered : ∀ t, InSupport w t → ∃ i, t ∈ range (g.directEmbedding i).toCylinderPlacement.f

end PlacedDisks

abbrev pathContext (s : F.Decomposable) : SurfaceContexts :=
  ⟨Opposite.op Topology.Prism.interval, 1, fun _ => ⟨F, s⟩⟩

abbrev endAt (s : F.Decomposable) (t : Topology.Prism.interval) :
    pathContext s ⟶ SurfaceContexts.singleContext s :=
  Grothendieck.lift _ (Topology.Prism.const _ t).op _

lemma active_endAt (s : F.Decomposable) (t : Topology.Prism.interval) :
    Active (endAt s t) :=
  (TermContext.active_iff (endAt s t).fiber).mpr fun i => ⟨i, rfl⟩

abbrev SurfaceDiagram (M : Marked h) (s : F.Decomposable) :=
  M.base.obj (SurfaceContexts.singleContext s)

open MonoidalCategory

structure SurfaceRealization (M : Marked h) (D : AnnularModelAt R b models h)
    (l : WireTransport R h) where
  toCylinder {F : ProductChart} (s : F.Decomposable) :
    (SurfaceDiagram M s).marked ⟶ (R.emptyBoundaryCategory h F.cylinder).indexed
  ff {F : ProductChart} (s : F.Decomposable) : MarkedDG.QuasiFullyFaithful (toCylinder s)
  unary {F G : ProductChart} (s : F.Decomposable) (t : G.Decomposable) (p : DirectEmbedding F G) :
    MarkedDG.strict (M.base.map (SurfaceContexts.active_placement s t p.toFiberEmbedding)) ≫ toCylinder t =
      toCylinder s ≫ (R.one (p.unaryOperation R h)).markedMap
  binary {A : Atlas} (s : A.Decomposable) (i : Fin 2 → A.Label) (k : A.Label)
    (p : SplitDirectEmbedding (A.productChart (i 0)) (A.productChart (i 1)) (A.productChart k)) :
    MarkedDG.strict (M.base.map ((atlasInclusion s).active (AtlasContexts.binaryPlacement_active i k p))) ≫ toCylinder (s k) =
    MarkedDG.strict (M.base.split ((atlasInclusion s).cuts (AtlasContexts.tie i))) ≫
      (toCylinder (s (i 0)) ⊗ₘ toCylinder (s (i 1))) ≫
      (R.binaryOp (p.two R h)).markedMap
  motion {F : ProductChart} (s : F.Decomposable)
    (a b : (M.base.obj (pathContext s)).Obj) (x : unitInterval → PhasedTangle (nil h F.cylinder))
    (v : SmoothMotion x) (u : (M.base.obj (pathContext s)).marked.dg.cohomHom a b) :
    let atTime := fun t : unitInterval =>
      MarkedDG.strict (M.base.map (active_endAt s t)) ≫ toCylinder s
    (∀ t, (atTime t).obj a = x 0) →
    (∀ t, (atTime t).obj b = x t) →
    (atTime 0).monoidMap (ArrowMonoid.tag u) = 1 →
    (atTime 1).monoidMap (ArrowMonoid.tag u) = ArrowMonoid.tag (l x v).val
  matches_labels {F : ProductChart} (s : F.Decomposable) (g : PlacedDisks h F) :
    g.Realizes D ((toCylinder s).obj (g.imageMark s M))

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

variable {h : PhaseMode} {A : Atlas}

abbrev diskWordContextWide (h : PhaseMode) (k : A.Key) :=
  (morningAtlasContexts A k).obj ∘ diskWordContext h

abbrev localDisk (X : Marked h) : MarkedDiagram (diskWordContext h) :=
  (MarkedDiagram.pull _ (atlasInclusion diskAtlas_decomposable)).obj X

abbrev localWide (s : A.Decomposable) (k : A.Key) (X : Marked h) :
    MarkedDiagram (diskWordContextWide h k) :=
  (MarkedDiagram.pull _ (atlasInclusion s.withDisk)).obj X

namespace PlacedDisks

variable (k : A.Key) (i : A.withDisk.Label)

abbrev placeAtlas (g : PlacedDisks h (A.withDisk.productChart i)) :
    diskWordContextWide h k g.words ⟶ AtlasContexts.singleContext A.withDisk i :=
  AtlasContexts.merge _ i (g.disjointFamily false)

lemma active_familyPlacement (g : PlacedDisks h (A.withDisk.productChart i)) :
    Active (g.placeAtlas k i) :=
  (AtlasContexts.active_iff _).mpr fun _ => ⟨(0 : Fin 1), trivial⟩

abbrev spotWide (g : PlacedDisks h (A.withDisk.productChart i)) :
    MarkedDiagram.Spot (diskWordContextWide h k) (AtlasContexts.singleContext A.withDisk i) :=
  MarkedDiagram.transport _ (g.active_familyPlacement k i) (MarkedDiagram.projectLabel _ g.words)

abbrev placeDisk (g : PlacedDisks h disk) :
    diskWordContext h g.words ⟶ diskMarking.one :=
  AtlasContexts.merge (diskWordContext h g.words) () (g.disjointFamily false)

lemma active_diskPlacement (g : PlacedDisks h disk) :
    Active g.placeDisk :=
  (AtlasContexts.active_iff _).mpr fun _ => ⟨(0 : Fin 1), trivial⟩

abbrev spotDisk (g : PlacedDisks h disk) :
    MarkedDiagram.Spot (diskWordContext h) diskMarking.one :=
  MarkedDiagram.transport _ g.active_diskPlacement (MarkedDiagram.projectLabel _ g.words)

end PlacedDisks

def DegreeBound (c : Cochain) : Prop :=
  ∀ u : Morita.Cohomology c, ∀ {d}, Morita.Homogeneous d u → u ≠ 0 → d.1 ≤ 0 ∧ 0 ≤ d.2 ∧
    (d.2 = 0 → d.1 = 0)

structure DegreeZeroComparison {c d : Cochain} (f : Morita.CohomologyMap c d) : Prop where
  bij : Set.BijOn f {u | Morita.Homogeneous 0 u} {v | Morita.Homogeneous 0 v}
  degreeBound : DegreeBound d

abbrev byIncludeDisk {B X : Marked h} (s : A.Decomposable) (k : A.Key) :
    DerivedHom (localWide s k B) (localWide s k X) → DerivedHom (localDisk B) (localDisk X) :=
  (MarkedDiagram.derives_pull (diskWordContext h) (includeDisk A k)).map

abbrev byRestrictAtlas {B X : Marked h} (s : A.Decomposable) {I : Type} (r : I → A.Label)
    (k : (A.pull r).Key) :
    DerivedHom (localWide s (fun e => r (k e)) B) (localWide s (fun e => r (k e)) X) →
      DerivedHom (localWide (A := A.pull r) (fun _ => s _) k B)
        (localWide (A := A.pull r) (fun _ => s _) k X) :=
  (MarkedDiagram.derives_pull (diskWordContextWide h k) (restrictAtlas A r)).map

structure MarkedComparison (B X : Marked h) where
  diskMap : DerivedHom (localDisk B) (localDisk X)
  atlasMap {A : Atlas} (s : A.Decomposable) (k : A.Key) :
    DerivedHom (localWide s k B) (localWide s k X)
  includeDisk {A : Atlas} (s : A.Decomposable) (k : A.Key) :
    byIncludeDisk s k (atlasMap s k) =
      diskMap
  restrictAtlas {A : Atlas} (s : A.Decomposable) {I : Type} (r : I → A.Label) (k : (A.pull r).Key) :
    byRestrictAtlas s r k (atlasMap s (fun e => r (k e))) =
      atlasMap (A := A.pull r) (fun _ => s _) k
  append (s t : DiskWords h) :
    MarkedDiagram.Joined _ (DiskWords.partition s t).arrow
      (MarkedDiagram.projectLabel _ (s.append t)) (MarkedDiagram.projectLabel _ s)
      (MarkedDiagram.projectLabel _ t) diskMap
  vacuum :
    (MarkedDiagram.watch (diskWordContext h) (diskWordContext h (.nil h))).TransportsId
      (MarkedDiagram.projectLabel _ _) (MarkedDiagram.vacant _ _) diskMap
  degreeZeroComparison {A : Atlas} (s : A.Decomposable) (k : A.Key) (i : A.withDisk.Label)
    (g t : PlacedDisks h (A.withDisk.productChart i)) :
    DegreeZeroComparison (MarkedDiagram.call _ (g.spotWide k i) (t.spotWide k i) (atlasMap s k))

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

variable {h : PhaseMode} {A : Atlas} {R : PhasedCategories} {b : CylinderOps} {F G J : ProductChart}
  {D : AnnularModelAt R b models h}

namespace PlacedDisks

lemma ext {g t : PlacedDisks h F} (e : g.nodes = t.nodes) : g = t := by
  have len : g.words.n = t.words.n := by simpa only [nodes,List.length_ofFn] using congrArg List.length e
  obtain ⟨⟨n, w⟩, r, _⟩ := g
  obtain ⟨⟨m, u⟩, p, _⟩ := t
  cases len
  have l := List.ofFn_injective e
  have : w = u := funext fun i => Subtype.ext (congrArg PlacedWord.word (congrFun l i))
  have : r = p := funext fun i => congrArg PlacedWord.directEmbedding (congrFun l i)
  subst p u; rfl

def empty (h : PhaseMode) (F : ProductChart) : PlacedDisks h F where
  words := .nil h
  directEmbedding := Fin.elim0
  disjointImages i := Fin.elim0 i

def ofWord (w : nonemptyWord h) : PlacedDisks h disk where
  words := .one w
  directEmbedding _ := .refl disk
  disjointImages {i j} h := (h (Subsingleton.elim (α := Fin 1) i j)).elim

def pushforward (p : DirectEmbedding F G) (g : PlacedDisks h F) : PlacedDisks h G where
  words := g.words
  directEmbedding i := (g.directEmbedding i).comp p
  disjointImages {i j} h := disjoint_left.mpr (by
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    exact disjoint_left.mp (g.disjointImages h) ⟨x, rfl⟩ ⟨y, p.inj e⟩)

def join (p : SplitDirectEmbedding F G J) (g : PlacedDisks h F) (t : PlacedDisks h G) :
    PlacedDisks h J where
  words := g.words.append t.words
  directEmbedding := Fin.append (g.pushforward p.l).directEmbedding (t.pushforward p.r).directEmbedding
  disjointImages := by
    have d (i j) : Disjoint (range ((g.pushforward p.l).directEmbedding i).base)
        (range ((t.pushforward p.r).directEmbedding j).base) :=
      disjoint_left.mpr (by
        rintro _ ⟨x, rfl⟩ ⟨y, e⟩
        exact disjoint_left.mp p.disjointImages ⟨_, rfl⟩ ⟨_, e⟩)
    intro i j h
    change Fin (g.words.n+t.words.n) at i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right]
    · exact (g.pushforward p.l).disjointImages fun e => h (congrArg _ e)
    · exact d _ _
    · exact (d _ _).symm
    · exact (t.pushforward p.r).disjointImages fun e => h (congrArg _ e)

lemma nodes_shift (p : DirectEmbedding F G) (g : PlacedDisks h F) :
    (g.pushforward p).nodes = g.nodes.map (·.postcompose p) := by
  rw [nodes, nodes, List.map_ofFn]
  rfl

lemma shift_refl (g : PlacedDisks h F) : g.pushforward (.refl _) = g := by
  apply ext; rw [nodes_shift]; simp only [PlacedWord.load_refl, List.map_id']

lemma nodes_join (p : SplitDirectEmbedding F G J) (g : PlacedDisks h F) (t : PlacedDisks h G) :
    (g.join p t).nodes = g.nodes.map (·.postcompose p.l) ++ t.nodes.map (·.postcompose p.r) := by
  rw [← nodes_shift, ← nodes_shift]
  have e :
      (g.join p t).placedWord = Fin.append (n := t.words.n) (m := g.words.n)
        (g.pushforward p.l).placedWord (t.pushforward p.r).placedWord := by
    funext i
    change Fin (g.words.n+t.words.n) at i
    cases i using Fin.addCases <;> simp only [placedWord, join, DiskWords.append, Fin.append_left, Fin.append_right] <;> rfl
  unfold nodes
  rw [e, List.ofFn_add]
  simp only [show ∀ (i : Fin g.words.n) h, Fin.castLE (m := g.words.n + t.words.n) h i =
      Fin.castAdd _ i
    from fun _ _ => rfl, Fin.append_left, Fin.append_right]

variable (k : A.Key) (i j : A.withDisk.Label)
  (p : DirectEmbedding (A.withDisk.productChart i) (A.withDisk.productChart j))
  (g : PlacedDisks h (A.withDisk.productChart i))

lemma place_leg :
    g.placeAtlas k i ≫ AtlasContexts.unaryPlacement i j p = (g.pushforward p).placeAtlas k j := by
  apply AtlasContexts.ext; · rfl
  intro v
  cases Subsingleton.elim (0 : Fin 1) v
  have h : AtlasContexts.hits (AtlasContexts.unaryPlacement i j p) (0 : Fin 1) (0 : Fin 1) := rfl
  apply DisjointFamily.ext; · exact (fun n => iff_of_true ⟨_, h, trivial⟩ trivial)
  intro n _ _
  exact AtlasContexts.embeddingFamily_comp (show AtlasContexts.hits (g.placeAtlas k i) n
      (0 : Fin 1) from trivial) h

lemma spot_leg :
    MarkedDiagram.transport _ (AtlasContexts.active_unaryPlacement i j p) (g.spotWide k i) =
      (g.pushforward p).spotWide k j := by
  rw [spotWide, ← MarkedDiagram.transport_active_comp]
  exact MarkedDiagram.transport_active_congr _ _ _ _ (g.place_leg k i j p)

end PlacedDisks

private lemma exists_placedDisks {x : DiskLabel h F} (p : Generated D x) :
    ∃ g : PlacedDisks h F, g.nodes = x.nodes := by
  induction p with
  | vac F => exact ⟨.empty h F,rfl⟩
  | ofWord w =>
    by_cases e : w.n = 0
    · rw [diskLabel_n e]
      exact ⟨.empty h disk, rfl⟩
    · exact ⟨.ofWord ⟨w, e⟩, by simp only [DiskLabel.ofWord, ite_eq_right e]; rfl⟩
  | pushforward p _ ih =>
    obtain ⟨g, e⟩ := ih
    exact ⟨g.pushforward p, by rw [g.nodes_shift, e]; rfl⟩
  | join p _ _ ih ih' =>
    obtain ⟨g, e⟩ := ih
    obtain ⟨t, f⟩ := ih'
    exact ⟨g.join p t, by rw [g.nodes_join, e, f]; rfl⟩

def placedDisks (x : Configuration D F) := (exists_placedDisks x.generated).choose

lemma placedDisks_nodes (x : Configuration D F) : (placedDisks x).nodes = x.nodes :=
  (exists_placedDisks x.generated).choose_spec

lemma placedDisks_eq {x : Configuration D F} {g : PlacedDisks h F} (e : g.nodes = x.nodes) :
    placedDisks x = g :=
  PlacedDisks.ext ((placedDisks_nodes x).trans e.symm)

lemma placedDisks_shift (x : Configuration D F) (p : DirectEmbedding F G) :
    placedDisks (x.pushforward p) = (placedDisks x).pushforward p := by
  apply placedDisks_eq
  rw [PlacedDisks.nodes_shift, placedDisks_nodes, Configuration.nodes_shift]

lemma placedDisks_join (x : Configuration D F) (y : Configuration D G)
    (p : SplitDirectEmbedding F G J) :
    placedDisks (x.join p y) = (placedDisks x).join p (placedDisks y) := by
  apply placedDisks_eq
  rw [PlacedDisks.nodes_join, placedDisks_nodes, placedDisks_nodes, Configuration.nodes_join]

lemma realizes_configuration {x : Configuration D F} {g : PlacedDisks h F} (e : g.nodes = x.nodes) :
    g.Realizes D x.boundaryLabel where
  restrictsTo i := x.generated.restrictsTo (g.placedWord i) (e ▸ List.mem_ofFn.mpr ⟨i, rfl⟩)
  covered _ h := by
    obtain ⟨n, f, k⟩ := x.generated.covered _ h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (e.symm ▸ f)
    exact ⟨i, k⟩

open Skein.FramedFamily

lemma PlacedDisks.Realizes.unique {g : PlacedDisks h F} {x y : PhasedTangle (nil h F.cylinder)}
    (p : g.Realizes D x) (q : g.Realizes D y) : x = y := by
  have both (t) : x.tangle.w t = y.tangle.w t ∧ x.phase t = y.phase t := by
    by_cases a : ∃ i, t ∈ range (g.directEmbedding i).toCylinderPlacement.f
    · obtain ⟨i, s, rfl⟩ := a
      have b := p.restrictsTo i
      have c := q.restrictsTo i
      exact ⟨(LocalDiffeoAt.cancel ((g.directEmbedding i).toCylinderPlacement.preservesOrientation.regular s)).mp
        (congrFun (b.w.trans c.w.symm) _), congrFun (b.u.trans c.u.symm) _⟩
    have z (w : PhasedTangle (nil h F.cylinder)) (r : g.Realizes D w) :
        w.tangle.w t = 0 ∧ w.phase t = 1 :=
      ⟨by_contradiction fun k => a (r.covered _ (.inl k)),
        by_contradiction fun k => a (r.covered _ (.inr k))⟩
    exact ⟨(z x p).1.trans (z y q).1.symm, (z x p).2.trans (z y q).2.symm⟩
  exact PhasedTangle.ext (funext fun t => (both t).1) (funext fun t => (both t).2)

theorem SurfaceRealization.imageMark_eq_boundaryLabel {M : Marked h} {l : WireTransport R h}
    (d : SurfaceRealization M D l)
    (s : F.Decomposable) {g : PlacedDisks h F} {x : Configuration D F} (e : g.nodes = x.nodes) :
    (d.toCylinder s).obj (g.imageMark s M) = x.boundaryLabel :=
  (d.matches_labels s g).unique (realizes_configuration e)

end Holonomy.PlacementComparison

end

end OAI.Geometry.ExoticSphere

/-! ## The sphere graph -/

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

variable {h : PhaseMode} {A : Atlas} {R : PhasedCategories} {b : CylinderOps} {F G J : ProductChart}
  {D : AnnularModelAt R b models h}

variable {B M : Marked h} (m : MarkedComparison B M)

open MarkedDiagram

abbrev SurfaceClasses (B : Marked h) (s : F.Decomposable) :=
  ArrowMonoid (SurfaceDiagram B s).marked.dg

abbrev markedHom (B : Marked h) (s : F.Decomposable) (g t : PlacedDisks h F) :=
  (SurfaceDiagram B s).marked.dg.homComplex (g.imageMark s B) (t.imageMark s B)

abbrev legMap (B : Marked h) (s : F.Decomposable) (t : G.Decomposable) (p : DirectEmbedding F G) :
    (SurfaceDiagram B s).marked ⟶ (SurfaceDiagram B t).marked :=
  MarkedDG.strict (B.base.map (SurfaceContexts.active_placement s t p.toFiberEmbedding))

lemma legMap_id (B : Marked h) (s : F.Decomposable) :
    legMap B s s (.refl _) = 𝟙 _ := by
  have a : (singletonAtlas F).Decomposable := fun _ => s
  have e : SurfaceContexts.placement s s (.refl _) = 𝟙 _ :=
    (congrArg (includeContexts a false).map (AtlasContexts.unaryPlacement_id (A := singletonAtlas F) ())).trans ((includeContexts a false).map_id _)
  suffices ∀ (f : SurfaceContexts.singleContext s ⟶ SurfaceContexts.singleContext s)
      (hf : Active f), f = 𝟙 _ →
      MarkedDG.strict (B.base.map hf) = 𝟙 _ from this _ _ e
  rintro _ _ rfl
  rw [B.base.map_id]
  rfl

namespace MarkedComparison

def AtlasRelation (s : A.Decomposable) (k : A.Key) (i : A.withDisk.Label)
    (g t : PlacedDisks h (A.withDisk.productChart i)) :
    SurfaceClasses B (s.withDisk i) → SurfaceClasses M (s.withDisk i) → Prop :=
  (watch _ _).RepresentsImage (g.spotWide k i) (t.spotWide k i) (m.atlasMap s k)

def DiskRelation (g t : PlacedDisks h disk) :
    SurfaceClasses B disk_decomposable → SurfaceClasses M disk_decomposable → Prop :=
  (watch _ _).RepresentsImage g.spotDisk t.spotDisk m.diskMap

lemma atlasRelation_leg (s : A.Decomposable) (k : A.Key) (i j : A.withDisk.Label)
    (p : DirectEmbedding _ _) (g t : PlacedDisks h (A.withDisk.productChart i)) {a b}
    (e : m.AtlasRelation s k i g t a b) :
    m.AtlasRelation s k j (g.pushforward p) (t.pushforward p)
      ((legMap B (s.withDisk i) (s.withDisk j) p).monoidMap a)
      ((legMap M (s.withDisk i) (s.withDisk j) p).monoidMap b) := by
  unfold AtlasRelation
  rw [← PlacedDisks.spot_leg k i j p, ← PlacedDisks.spot_leg k i j p]
  exact Evaluation.RepresentsImage.move _ (MarkedDiagram.act _
      (AtlasContexts.active_unaryPlacement i j p)) e

lemma atlasRelation_includeDisk (s : A.Decomposable) (k : A.Key) (g t : PlacedDisks h disk) (a b) :
    m.DiskRelation g t a b ↔ m.AtlasRelation s k (Atlas.start k) g t a b := by
  unfold DiskRelation
  rw [← m.includeDisk s k]
  exact (watch _ _).representsImage_pull g.spotDisk t.spotDisk
    (MarkedDiagram.derives_pull (diskWordContext h) (Holonomy.includeDisk A k)) (m.atlasMap s k)

lemma atlasRelation_restrictAtlas (s : A.Decomposable) {I : Type} (r : I → A.Label)
    (k : (A.pull r).Key)
    (i : (A.pull r).withDisk.Label) (g t : PlacedDisks h ((A.pull r).withDisk.productChart i))
      (a b) :
    m.AtlasRelation (A := A.pull r) (fun _ => s _) k i g t a b ↔
      m.AtlasRelation s (fun e => r (k e)) (OptionalIndex.map r i) g t a b := by
  unfold AtlasRelation
  rw [← m.restrictAtlas s r k]
  exact (watch _ _).representsImage_pull (g.spotWide k i) (t.spotWide k i)
    (MarkedDiagram.derives_pull (diskWordContextWide h k) (Holonomy.restrictAtlas A r))
    (m.atlasMap s (fun e => r (k e)))

def surfaceMap (s : F.Decomposable) (g t : PlacedDisks h F) :
    Morita.CohomologyMap (markedHom B s g t) (markedHom M s g t) :=
  let i := (singletonAtlas F).send ()
  let k := (singletonAtlas F).base
  call _ (g.spotWide k i) (t.spotWide k i)
    (m.atlasMap (A := singletonAtlas F) (fun _ => s) k)

lemma surfaceMap_degreeZeroComparison (s : F.Decomposable) (g t : PlacedDisks h F) :
    DegreeZeroComparison (m.surfaceMap s g t) :=
  m.degreeZeroComparison (A := singletonAtlas F) (fun _ => s) _ ((singletonAtlas F).send ()) g t

def ClassRelation (s : F.Decomposable) (g t : PlacedDisks h F) (a : SurfaceClasses B s)
    (b : SurfaceClasses M s) :
    Prop :=
  ∃ u : Morita.Cohomology (markedHom B s g t), ArrowMonoid.tag u = a ∧ ArrowMonoid.tag
    (m.surfaceMap s g t u) = b

lemma classRelation_singletonAtlas (s : F.Decomposable) (g t : PlacedDisks h F) (a b) :
    m.ClassRelation s g t a b ↔ m.AtlasRelation (A := singletonAtlas F) (fun _ => s)
      (singletonAtlas F).base
      ((singletonAtlas F).send ()) g t a b :=
  Iff.rfl

lemma classRelation_includeDirect (g t : PlacedDisks h disk) (a b) :
    m.ClassRelation disk_decomposable g t a b ↔ m.DiskRelation g t a b := by
  let k := diskAtlas.base
  let i := diskAtlas.send ()
  let j := Atlas.start k
  rw [m.classRelation_singletonAtlas, m.atlasRelation_includeDisk diskAtlas_decomposable k]
  constructor
  · intro e
    have h := m.atlasRelation_leg diskAtlas_decomposable k i j (.refl _) g t e
    erw [PlacedDisks.shift_refl, PlacedDisks.shift_refl, legMap_id, legMap_id,
        MarkedDG.id_monoidMap, MarkedDG.id_monoidMap] at h
    exact h
  · intro e
    have h := m.atlasRelation_leg diskAtlas_decomposable k j i (.refl _) g t e
    erw [PlacedDisks.shift_refl, PlacedDisks.shift_refl, legMap_id, legMap_id,
        MarkedDG.id_monoidMap, MarkedDG.id_monoidMap] at h
    exact h

lemma classRelation_atlasRelation (s : A.Decomposable) (k : A.Key) (i : A.withDisk.Label)
    (g t : PlacedDisks h (A.withDisk.productChart i)) (a b) :
    m.ClassRelation (s.withDisk i) g t a b ↔ m.AtlasRelation s k i g t a b := by
  rcases i with ⟨_ | _,v⟩
  · cases A.key_eq k v
    exact (m.classRelation_includeDirect g t a b).trans (m.atlasRelation_includeDisk s k g t a b)
  · let r : Unit → A.Label := fun _ => v rfl
    let v₀ : (A.pull r).Key := (A.pull r).base
    rw [A.key_eq k (fun e => r (v₀ e))]
    exact m.atlasRelation_restrictAtlas s r v₀ ((A.pull r).send ()) g t a b

lemma classRelation_leg (s : F.Decomposable) (t : G.Decomposable) (p : DirectEmbedding F G)
    (g g' : PlacedDisks h F)
    {a b} (e : m.ClassRelation s g g' a b) :
    m.ClassRelation t (g.pushforward p) (g'.pushforward p)
      ((legMap B s t p).monoidMap a) ((legMap M s t p).monoidMap b) :=
  let i := (pairAtlas F G).send false
  let j := (pairAtlas F G).send true
  let k := (pairAtlas F G).base
  have h := (m.classRelation_atlasRelation (pairAtlas_decomposable s t) k i _ _ _ _).mp e
  (m.classRelation_atlasRelation (pairAtlas_decomposable s t) k j _ _ _ _).mpr
    (m.atlasRelation_leg (pairAtlas_decomposable s t) k i j p _ _ h)

lemma classRelation_one (s : F.Decomposable) (g : PlacedDisks h F) :
    m.ClassRelation s g g 1 1 := by
  rw [m.classRelation_singletonAtlas]
  apply Evaluation.representsImage_one

lemma classRelation_mul (s : F.Decomposable) {g t u : PlacedDisks h F} {a b c d}
    (e : m.ClassRelation s g t a b) (f : m.ClassRelation s t u c d) :
    m.ClassRelation s g u (a * c) (b * d) := by
  rw [m.classRelation_singletonAtlas] at e f ⊢
  exact Evaluation.RepresentsImage.mul e f

lemma atlasMap_empty (s : A.Decomposable) (k : A.Key) :
    (watch (diskWordContextWide h k) _).TransportsId (projectLabel _ (.nil h)) (vacant _ _)
      (m.atlasMap s k) := by
  erw [← widen_vacant (diskWordContext h) (Holonomy.includeDisk A k) (diskWordContext h (.nil h))]
  refine ((watch _ _).transportsId_pull
    (projectLabel _ _) (vacant _ _) (MarkedDiagram.derives_pull (diskWordContext h) (Holonomy.includeDisk A k))
    (m.atlasMap s k)).mp ?_
  have e := m.vacuum
  rw [← m.includeDisk s k] at e
  exact e

lemma atlasMap_vacuum (s : A.Decomposable) (k : A.Key) (i : A.withDisk.Label) :
    (watch _ _).TransportsId ((PlacedDisks.empty h _).spotWide k i) (vacant _ _)
      (m.atlasMap s k) := by
  rw [vacant_eq_transport _ ((PlacedDisks.empty h _).active_familyPlacement k i)]
  exact Evaluation.TransportsId.move (watch _ _) (MarkedDiagram.act _
      ((PlacedDisks.empty h _).active_familyPlacement k i))
    (m.atlasMap_empty s k)

lemma atlasMap_append (s : A.Decomposable) (k : A.Key) (v w : DiskWords h) :
    MarkedDiagram.Joined _ ((Holonomy.includeDisk A k).cuts (DiskWords.partition v w).arrow)
      (projectLabel _ (v.append w)) (projectLabel _ v) (projectLabel _ w) (m.atlasMap s k) := by
  have e := m.append v w
  rw [← m.includeDisk s k] at e
  exact (joined_pull _ (DiskWords.partition v w).arrow (Holonomy.includeDisk A k)
    (projectLabel (diskWordContext h) (v.append w)) (projectLabel _ v) (projectLabel _ w) (m.atlasMap s k)).mp e

end MarkedComparison

end Holonomy.PlacementComparison

end

end OAI.Geometry.ExoticSphere
