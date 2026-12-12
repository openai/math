import OAI.Geometry.ExoticSphere.Holonomy.DegreeZeroEvaluation

/-!
The paired marking of two disk configurations splits into the original markings and pushes forward
to their join.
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

variable {h : PhaseMode} {A : Atlas} {R : PhasedCategories} {b : CylinderOps} {F G J : ProductChart}
  {D : AnnularModelAt R b models h}

variable {B M : Marked h} (m : MarkedComparison B M)

open MarkedDiagram

abbrev includeSubword (k : A.Key) {s t : DiskWords h} (r : DiskWords.Subsequence s t) :
    diskWordContextWide h k s ⟶ diskWordContextWide h k t :=
  (morningAtlasContexts A k).map r.arrow

variable (s : A.Decomposable) (k : A.Key) (i : Fin 2 → A.withDisk.Label)
  (j : A.withDisk.Label)
  (p : SplitDirectEmbedding (A.withDisk.productChart (i 0)) (A.withDisk.productChart (i 1))
      (A.withDisk.productChart j))

variable (g : PlacedDisks h (A.withDisk.productChart (i 0)))
  (t : PlacedDisks h (A.withDisk.productChart (i 1)))

private lemma graft_exists :
    ∃ a : diskWordContextWide h k (g.words.append t.words) ⟶ AtlasContexts.pairContext i,
      Active a ∧
      a ≫ AtlasContexts.pairProjection i 0 = includeSubword k (g.words.inclLeft t.words) ≫
        g.placeAtlas k (i 0) ∧
      a ≫ AtlasContexts.pairProjection i 1 = includeSubword k (g.words.inclRight t.words) ≫
        t.placeAtlas k (i 1) :=
  graft rfl (AtlasContexts.tie i)
    (((includeDisk A k).cuts (DiskWords.partition g.words t.words).arrow).complementary.post
      (g.active_familyPlacement k (i 0)) (t.active_familyPlacement k (i 1)))

def joinWitness := (graft_exists k i g t).choose

lemma joinWitness_active : Active (joinWitness k i g t) := (graft_exists ..).choose_spec.1

lemma joinWitness_l :
    joinWitness k i g t ≫ AtlasContexts.pairProjection i 0 = includeSubword k
      (g.words.inclLeft t.words) ≫ g.placeAtlas k (i 0) :=
  (graft_exists ..).choose_spec.2.1

lemma joinWitness_r :
    joinWitness k i g t ≫ AtlasContexts.pairProjection i 1 = includeSubword k
      (g.words.inclRight t.words) ≫ t.placeAtlas k (i 1) :=
  (graft_exists ..).choose_spec.2.2

abbrev placedDisksSpot : Spot (diskWordContextWide h k) (AtlasContexts.pairContext i) :=
  transport _ (joinWitness_active k i g t) (projectLabel _ _)

lemma placedDisksJoined :
    Joined _ (AtlasContexts.tie i) (placedDisksSpot k i g t) (g.spotWide k _) (t.spotWide k _)
      (m.atlasMap s k) := by
  exact (m.atlasMap_append s k g.words t.words).map_join (AtlasContexts.tie i)
    (joinWitness_active k i g t)
    (g.active_familyPlacement k _) (t.active_familyPlacement k _) (joinWitness_l ..) (joinWitness_r ..)

lemma through_projection (l : Fin 2) {v : DiskWords h} {a : diskWordContextWide h k v ⟶
      AtlasContexts.pairContext i}
    (u : PlacedDisks h (A.withDisk.productChart (i l))) (r : DiskWords.Subsequence v u.words)
    (e : a ≫ AtlasContexts.pairProjection i l = includeSubword k r ≫ u.placeAtlas k _)
    (b : u.words.Pos) :
    ∃ h : AtlasContexts.hits a (r.index b) l, AtlasContexts.embeddingFamily a h =
      .fix Topology.Prism.unit (u.directEmbedding b) := by
  -- Compute the marked hit of the composite.
  have e' : ∃ h : AtlasContexts.hits (a ≫ AtlasContexts.pairProjection i l) (r.index b) (0 : Fin 1),
      AtlasContexts.embeddingFamily _ h = .fix Topology.Prism.unit (u.directEmbedding b) := by
    rw [e]
    exact ⟨_, (AtlasContexts.embeddingFamily_comp
      (show AtlasContexts.hits (includeSubword k r) (r.index b) b from rfl)
      (show AtlasContexts.hits (u.placeAtlas k (i l)) b (0 : Fin 1) from trivial)).trans
        (EmbeddingFamily.refl_compose _)⟩
  obtain ⟨h, p⟩ := e'
  obtain ⟨j, h', q⟩ := (AtlasContexts.hits_comp ..).mp h
  cases (show j = l from h')
  rw [AtlasContexts.embeddingFamily_comp q h'] at p
  exact ⟨q, (EmbeddingFamily.compose_refl _).symm.trans p⟩

lemma joinWitness_left (a : g.words.Pos) :
    ∃ h : AtlasContexts.hits (joinWitness k i g t) (Fin.castAdd t.words.n a) 0,
      AtlasContexts.embeddingFamily _ h = .fix Topology.Prism.unit (g.directEmbedding a) :=
  through_projection k i 0 g (g.words.inclLeft t.words) (joinWitness_l k i g t) a

lemma joinWitness_right (a : t.words.Pos) :
    ∃ h : AtlasContexts.hits (joinWitness k i g t) (Fin.natAdd g.words.n a) 1,
      AtlasContexts.embeddingFamily _ h = .fix Topology.Prism.unit (t.directEmbedding a) :=
  through_projection k i 1 t (g.words.inclRight t.words) (joinWitness_r k i g t) a

lemma joinWitness_pairPlacement :
    joinWitness k i g t ≫ AtlasContexts.binaryPlacement i j p = (g.join p t).placeAtlas k j := by
  apply AtlasContexts.ext
  · exact Topology.Prism.ext fun _ => Topology.Prism.unit_eq ..
  intro r
  cases Subsingleton.elim (0 : Fin 1) r
  apply DisjointFamily.ext
  · intro a
    obtain ⟨b, e⟩ := (AtlasContexts.active_iff _).mp (joinWitness_active k i g t) a
    exact iff_of_true ⟨b, trivial, e⟩ trivial
  intro a
  have hit (l : Fin 2) :
      AtlasContexts.hits (AtlasContexts.binaryPlacement i j p) l (0 : Fin 1) := trivial
  change Fin (g.words.n + t.words.n) at a
  change ∀ (h : AtlasContexts.hits (joinWitness k i g t ≫ AtlasContexts.binaryPlacement i j p) a
      (0 : Fin 1)) (_ : True),
    AtlasContexts.embeddingFamily _ h = .fix Topology.Prism.unit (Fin.append (g.pushforward p.l).directEmbedding (t.pushforward p.r).directEmbedding a)
  cases a using Fin.addCases <;> rename_i a <;> intro h _
  · obtain ⟨u, v⟩ := joinWitness_left k i g t a
    erw [Fin.append_left, AtlasContexts.embeddingFamily_comp u (hit 0), v]; rfl
  · obtain ⟨u, v⟩ := joinWitness_right k i g t a
    erw [Fin.append_right, AtlasContexts.embeddingFamily_comp u (hit 1), v]; rfl

lemma placedDisksSpot_pairPlacement :
    transport _ (AtlasContexts.binaryPlacement_active i j p) (placedDisksSpot k i g t) =
      (g.join p t).spotWide k j := by
  rw [placedDisksSpot, ← transport_active_comp]
  exact transport_active_congr _ _ _ _ (joinWitness_pairPlacement k i j p g t)

end Holonomy.PlacementComparison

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

abbrev pathComponent (x : SurfaceContexts) (a : x.fiber.Pos) :
    x.surfacePathGroupoid a ⥤ PathGroupoid x :=
  SurfaceContexts.slotGroupoids.inclusion a

variable (s : A.Decomposable) (k : A.Key) (i : Fin 2 → A.withDisk.Label)
  (j : A.withDisk.Label)
  (p : SplitDirectEmbedding (A.withDisk.productChart (i 0)) (A.withDisk.productChart (i 1))
      (A.withDisk.productChart j))

abbrev pair := (includeContexts s.withDisk false).obj (AtlasContexts.pairContext i)

abbrev projection (a : Fin 2) :
    PlacementComparison.pair s i ⟶ SurfaceContexts.singleContext (s.withDisk (i a)) :=
  (includeContexts s.withDisk false).map (AtlasContexts.pairProjection i a)

lemma tie : Cuts (projection s i 0) (projection s i 1) :=
  (atlasInclusion s.withDisk).cuts (AtlasContexts.tie i)

lemma projection_proj (a : Fin 2) : Projects (projection s i a) := by
  fin_cases a
  · exact (tie s i).fst
  · exact (tie s i).snd

abbrev pairPlacement :
    PlacementComparison.pair s i ⟶ SurfaceContexts.singleContext (s.withDisk j) :=
  (includeContexts s.withDisk false).map (AtlasContexts.binaryPlacement i j p)

lemma active_pairPlacement : Active (pairPlacement s i j p) :=
  (atlasInclusion s.withDisk).active (AtlasContexts.binaryPlacement_active i j p)

abbrev pairInclusion (a : Fin 2) :
    (SurfaceContexts.pathFiber (s.withDisk (i a))).V ⥤ PathGroupoid
      (PlacementComparison.pair s i) :=
  SurfaceContexts.pathGroupoids.backwardMap (projection_proj s i a)

lemma inlet_pairInclusion (a : Fin 2) :
    SurfaceContexts.includePath (s.withDisk (i a)) 0 ⋙ pairInclusion s i a =
      pathComponent (PlacementComparison.pair s i) a := by
  have e : slotMap (projection s i a) a = some (0 : Fin 1) :=
    (TermContext.slotMap_some_iff (projection s i a).fiber _ _).mpr rfl
  have id : SurfaceContexts.slotGroupoids.send (projection s i a) e = 𝟭 _ :=
    EmbeddingFamily.thread_id
  have w := SurfaceContexts.slotGroupoids.send_receive (projection_proj s i a) e
  erw [id, Functor.id_comp] at w
  exact (SurfaceContexts.slotGroupoids.inertTransport_input (projection_proj s i a) e).trans (by erw [w]; rfl)

lemma along {x y : SurfaceContexts} {f : x ⟶ y} (hf : Active f)
    {a b} (e : slotMap f a = some b) :
    pathComponent x a ⋙ motion hf = SurfaceContexts.pushPath f e ⋙ pathComponent y b :=
  SurfaceContexts.slotGroupoids.activeTransport_input hf e

lemma surfaceDiagram_ext {s : F.Decomposable} {y : SurfaceContexts}
    {f g : (SurfaceContexts.pathFiber s).V ⥤ PathGroupoid y}
    (e : SurfaceContexts.includePath s 0 ⋙ f = SurfaceContexts.includePath s 0 ⋙ g) : f = g := by
  apply SumGroupoid.ext
  intro a
  cases Subsingleton.elim (0 : Fin 1) a
  exact e

lemma to_ball {x : SurfaceContexts} {s : F.Decomposable} {f : x ⟶ SurfaceContexts.singleContext s}
    (hf : Active f)
    (a) : slotMap f a = some (0 : Fin 1) := by
  obtain ⟨b, e⟩ := hf a
  cases Subsingleton.elim (0 : Fin 1) b
  exact e

lemma pairInclusion_pairPlacement (a : Fin 2) :
    pairInclusion s i a ⋙ motion (active_pairPlacement s i j p) =
      SurfaceContexts.placementPaths (s.withDisk (i a)) (s.withDisk j)
        (AtlasContexts.spanLine i j p a).toFiberEmbedding := by
  apply surfaceDiagram_ext
  rw [← Functor.assoc, inlet_pairInclusion]
  have e :=
    SurfaceContexts.active_placement (s.withDisk (i a)) (s.withDisk j)
      (AtlasContexts.spanLine i j p a).toFiberEmbedding
  exact (along (active_pairPlacement s i j p) (to_ball (active_pairPlacement s i j p) a)).trans
    (along e (to_ball e (0 : Fin 1))).symm

lemma pathRepresentation_pairInclusion (a : Fin 2) (ρ) :
    ((pathRepresentation (s.withDisk j) ρ).pull (motion (active_pairPlacement s i j p))).pull
      (pairInclusion s i a) =
      pathRepresentation (s.withDisk (i a)) ((AtlasContexts.spanLine i j p a).pull ρ) := by
  rw [← Holonomy.pull_comp, pairInclusion_pairPlacement, pathRepresentation_keel]

variable (x : Configuration D (A.withDisk.productChart (i 0)))
  (y : Configuration D (A.withDisk.productChart (i 1)))

abbrev includeLabel (a : Fin 2) (x : Configuration D (A.withDisk.productChart (i a))) :=
  (liftedLabel (s.withDisk (i a)) x).push (pairInclusion s i a).obj

abbrev pairLabel : LabelledWord h (PathGroupoid (PlacementComparison.pair s i)) :=
  LabelledWord.assemble SurfaceContexts.pathGroupoids.toSlotSystem (tie s i)
    (liftedLabel (s.withDisk (i 0)) x) (liftedLabel (s.withDisk (i 1)) y)

lemma pairLabel_eq :
    pairLabel s i x y = (includeLabel s i 0 x).append (includeLabel s i 1 y) := by
  unfold includeLabel
  have e (a : Fin 2) :
      (pairInclusion s i a).obj = SurfaceContexts.pathGroupoids.sourceSlot (projection_proj s i a) :=
    funext (SurfaceContexts.pathGroupoids.project_obj _)
  rw [e, e]; rfl

lemma liftedLabel_join :
    liftedLabel (s.withDisk j) (x.join p y) =
      (liftedLabel (s.withDisk j) (x.pushforward p.l)).append (liftedLabel (s.withDisk j)
          (y.pushforward p.r)) := by
  rw [liftedLabel, strandLabel_join, LabelledWord.push_append]; rfl

lemma includeLabel_pairPlacement (a : Fin 2) (z : Configuration D (A.withDisk.productChart (i a))) :
    (includeLabel s i a z).push (motion (active_pairPlacement s i j p)).obj =
      liftedLabel (s.withDisk j) (z.pushforward (AtlasContexts.spanLine i j p a)) := by
  rw [← push_keel (s.withDisk (i a)), ← pairInclusion_pairPlacement]
  rfl

lemma pairLabel_pairPlacement :
    (pairLabel s i x y).push (motion (active_pairPlacement s i j p)).obj =
      liftedLabel (s.withDisk j) (x.join p y) := by
  rw [pairLabel_eq, LabelledWord.push_append, includeLabel_pairPlacement, includeLabel_pairPlacement, liftedLabel_join s]; rfl

abbrev includedCenter (a : Fin 2) (r : DirectEmbedding disk (A.withDisk.productChart (i a))) :
    PathGroupoid (PlacementComparison.pair s i) :=
  (pairInclusion s i a).obj ((SurfaceContexts.constantPaths (s.withDisk (i a))).obj ⟨r.base (0, 0)⟩)

lemma map_center_eq {v : DiskWords h} {f : diskWordContextWide h k v ⟶ AtlasContexts.pairContext i}
    (hf : Active f) {w : v.Pos} {a : Fin 2} (hw : AtlasContexts.hits f w a)
    (r : DirectEmbedding disk (A.withDisk.productChart (i a)))
      (e : AtlasContexts.embeddingFamily f hw = .fix Topology.Prism.unit r) :
    (motion ((atlasInclusion s.withDisk).active hf)).obj (center v w) =
      includedCenter s i a r := by
  let F := (includeContexts s.withDisk false).map f
  have hit : slotMap F w = some a := (TermContext.slotMap_some_iff F.fiber w a).mpr hw
  let o := ((MappingGroupoid.constantFunctor Topology.Prism.unit disk.surface.X).obj ⟨(0, 0)⟩)
  refine (motion_obj ((atlasInclusion s.withDisk).active hf) hit o).trans ?_
  let p :=
    (MappingGroupoid.constantFunctor Topology.Prism.unit (A.withDisk.productChart
          (i a)).surface.X).obj ⟨r.base (0, 0)⟩
  have h : (SurfaceContexts.pushPath F hit).obj o = p := by
    change (((AtlasContexts.embeddingFamily f hw).groupoidMap (AtlasContexts.path f)).obj o) = p
    rw [e]; rfl
  erw [h]
  exact (Functor.congr_obj (inlet_pairInclusion s i a) p).symm

def includedPattern (a : Fin 2) (x : Configuration D (A.withDisk.productChart (i a))) :
    MatrixIndex (placedDisks x).words (includedCenter s i a ∘ (placedDisks x).directEmbedding)
      (includeLabel s i a x) :=
  (fold _ _ (placedDisks_nodes x)).push ((pairInclusion s i a).obj ∘
      (SurfaceContexts.constantPaths (s.withDisk (i a))).obj)

abbrev pairSpot := placedDisksSpot k i (placedDisks x) (placedDisks y)

lemma labelAt_pairSpot (c : StandardLabels h) :
    labelAt _ (pairSpot k i x y) (localWide s k c.band) =
      pairLabel s i x y := by
  rw [pairLabel_eq]
  refine c.mark_maps_to ((atlasInclusion s.withDisk).active (joinWitness_active k i (placedDisks x)
        (placedDisks y)))
    (matrixIndexAppend (includedPattern s i 0 x) (includedPattern s i 1 y)) ?_
  intro w
  change Fin ((placedDisks x).words.n+(placedDisks y).words.n) at w
  cases w using Fin.addCases <;> rename_i w
  · obtain ⟨h, e⟩ := joinWitness_left k i (placedDisks x) (placedDisks y) w
    erw [Fin.append_left]
    exact map_center_eq s k i (joinWitness_active k i (placedDisks x) (placedDisks y)) h _ e
  · obtain ⟨h, e⟩ := joinWitness_right k i (placedDisks x) (placedDisks y) w
    erw [Fin.append_right]
    exact map_center_eq s k i (joinWitness_active k i (placedDisks x) (placedDisks y)) h _ e

end Holonomy.PlacementComparison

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

section

private lemma tracks_onto {B C : DGCat} (f : B ⟶ C) (e : WeakEq f)
    (x y : B.Obj) {i j} (ex : f.obj x = i) (ey : f.obj y = j)
    (v : C.bundled.cohomology i j) :
    ∃ u : B.bundled.cohomology x y, MapsToClass f u v := by
  subst i j
  obtain ⟨u, rfl⟩ := ((quasi_iff_total _).mp (e.1 x y)).2 v
  exact ⟨u, (MarkedDG.Hom.monoidMap_tag _ _).trans (congrArg ArrowMonoid.tag
        (MarkedDG.strict_map f u))⟩

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {T : RepresentationTheory.Graded.DilationCharacter J}
  (E : PresentationDiagram J) (n : NowhereZero T)
  {z l r : J} {p : z ⟶ l} {q : z ⟶ r} (c : Cuts p q)
  (x y : LabelledWord h (E.presentedGroupoid l).V) (s t : LabelledWord h (E.presentedGroupoid r).V)

abbrev stitched := LabelledWord.assemble E.toSlotSystem c x s

lemma fracture_stitched :
    (split h E n c).obj (stitched E c x s) = (x, s) :=
  Prod.ext (LabelledWord.assembleL _ _ x s).eq (LabelledWord.assembleR _ _ x s).eq

variable {x y s t}

lemma glue_exists (v : Homology h x y) (w : Homology h s t) :
    ∃ u : Homology h (stitched E c x s) (stitched E c y t),
      MapsToPair (split h E n c) u v w :=
  tracks_onto (split h E n c)
    ((frameGroupoidSystem h).weightedDGDiagram_segal (frameGroupSplitting h) E
        (functionSystem_monoidal _) (n.allowedScaling _) c)
    _ _ (fracture_stitched E n c x s) (fracture_stitched E n c y t)
    (Morita.crossProduct v w)

lemma evaluation_glue (k : CategoryTheory.GroupoidCoefficients.Holonomy (E.presentedGroupoid z).V)
    (u : Homology h (stitched E c x s) (stitched E c y t))
    (v : Homology h x y) (w : Homology h s t)
    (e : MapsToPair (split h E n c) u v w) (a b i j) :
    evalClass h k u (Fin.append a i) (Fin.append b j) =
      evalClass h (k.pull (E.backwardMap c.fst)) v a b *
      evalClass h (k.pull (E.backwardMap c.snd)) w i j := by
  erw [evalClass_split h E n c k
    (LabelledWord.assembleL ..) (LabelledWord.assembleL ..) (LabelledWord.assembleR ..) (LabelledWord.assembleR ..)
    u v w e, LabelledWord.assembleL_col, LabelledWord.assembleL_col, LabelledWord.assembleR_col, LabelledWord.assembleR_col]

end

variable (s : A.Decomposable) (k : A.Key) (i : Fin 2 → A.withDisk.Label)
  (j : A.withDisk.Label)
  (p : SplitDirectEmbedding (A.withDisk.productChart (i 0)) (A.withDisk.productChart (i 1))
      (A.withDisk.productChart j))

variable (x y : Configuration D (A.withDisk.productChart (i 0)))
  (z t : Configuration D (A.withDisk.productChart (i 1)))
  (v : StrandClasses (s.withDisk (i 0)) x y) (w : StrandClasses (s.withDisk (i 1)) z t)

abbrev PairClasses := Homology h (pairLabel s i x z) (pairLabel s i y t)

abbrev JoinedClasses := StrandClasses (s.withDisk j) (x.join p z) (y.join p t)

abbrev splitPaths (h) := (SurfaceContexts.framePaths h).split (tie s i)

lemma pairPlacement_evaluation (ρ)
    (u : PairClasses s i x y z t) (d : JoinedClasses s i j p x y z t)
    (e : MapsToClass (send h (active_pairPlacement s i j p)) u d) :
    evaluateRepresentation (s.withDisk j) ρ (x.join p z) (y.join p t) d =
      evalClass h ((pathRepresentation (s.withDisk j) ρ).pull
          (motion (active_pairPlacement s i j p))) u :=
  send_evaluation (active_pairPlacement s i j p) _ (pairLabel_pairPlacement s i j p x z)
    (pairLabel_pairPlacement s i j p y t) e

theorem evaluateRepresentation_join :
    ∃ (u : PairClasses s i x y z t) (d : JoinedClasses s i j p x y z t),
      MapsToPair (splitPaths s i h) u v w ∧
      MapsToClass (send h (active_pairPlacement s i j p)) u d ∧
      ∀ ρ a b c e, evaluateRepresentation (s.withDisk j) ρ (x.join p z) (y.join p t) d
          (Fin.append a c) (Fin.append b e) =
        evaluateRepresentation (s.withDisk (i 0)) (p.l.pull ρ) x y v a b *
        evaluateRepresentation (s.withDisk (i 1)) (p.r.pull ρ) z t w c e := by
  obtain ⟨u, h⟩ := glue_exists SurfaceContexts.pathGroupoids (NowhereZero.none _) (tie s i) v w
  obtain ⟨d, f⟩ := send_tracks (active_pairPlacement s i j p)
    (pairLabel_pairPlacement s i j p x z) (pairLabel_pairPlacement s i j p y t) u
  refine ⟨u, d, h, f, fun ρ a b c e => ?_⟩
  rw [pairPlacement_evaluation s i j p x y z t ρ u d f]
  erw [evaluation_glue SurfaceContexts.pathGroupoids (NowhereZero.none _) (tie s i) _ u v w h,
    pathRepresentation_pairInclusion s i j p 0 ρ, pathRepresentation_pairInclusion s i j p 1 ρ]
  rfl

end Holonomy.PlacementComparison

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

open MonoidalCategory

section

universe u v
variable {C : Type u} [Category.{v} C] [Relative C]
  {x y : C} {S T : MarkedDG}
  (U V : Evaluation C)

structure TransportsClass (p q : U.Spot) (a : DerivedHom x y) (f : U.evaluate.obj y ⟶ S)
    {i j} {k l} (v : (U.evaluate.obj x).dg.cohomHom i j) (w : S.dg.cohomHom k l) : Prop where
  source_eq : U.label p x = i
  target_eq : U.label q x = j
  image_source_eq : f.obj (U.label p y) = k
  image_target_eq : f.obj (U.label q y) = l
  realizes_image {n} : U.RepresentsImage p q a (ArrowMonoid.tag v) n → f.monoidMap n = ArrowMonoid.tag w

lemma transportsClass_pair {p q : U.Spot} {r s : V.Spot}
    {a : DerivedHom x y} {f : U.evaluate.obj y ⟶ S} {g : V.evaluate.obj y ⟶ T}
    {i j k l I J K L}
    {v : (U.evaluate.obj x).dg.cohomHom i j} {w : S.dg.cohomHom k l}
    {v' : (V.evaluate.obj x).dg.cohomHom I J} {w' : T.dg.cohomHom K L}
    (h : TransportsClass U p q a f v w) (h' : TransportsClass V r s a g v' w') :
    TransportsClass (U.tensorProduct V) (U.tensorMark V p r) (U.tensorMark V q s) a (f ⊗ₘ g)
      (MarkedDG.pair v v') (MarkedDG.pair w w') := by
  obtain ⟨rfl, rfl, rfl, rfl, e⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl, e'⟩ := h'
  have b := e (U.representsImage p q a v)
  have c := e' (V.representsImage r s a v')
  erw [MarkedDG.Hom.monoidMap_tag] at b c
  cases ArrowMonoid.tag_inj b
  cases ArrowMonoid.tag_inj c
  refine ⟨rfl, rfl, rfl, rfl, fun h => ?_⟩
  rw [h.unique ((U.tensorProduct V).representsImage (U.tensorMark V p r) (U.tensorMark V q s) a
        (MarkedDG.tensorClass v v'))]
  erw [U.mapClass_tensorProduct V p q r s a v v', MarkedDG.Hom.monoidMap_tag, MarkedDG.tensor_pair]

lemma TransportsClass.tap {U} {p q : (U : Evaluation C).Spot} {a : DerivedHom x y}
    {f : U.evaluate.obj y ⟶ S} {i j k l}
    {v : (U.evaluate.obj x).dg.cohomHom i j} {w : S.dg.cohomHom k l}
    (e : TransportsClass U p q a f v w)
    {m n} (h : U.RepresentsImage p q a m n) (b : m = ArrowMonoid.tag v) :
    f.monoidMap n = ArrowMonoid.tag w :=
  e.realizes_image (b ▸ h)

end

section

universe u v
variable {I : Type} {J : Type u} [Category.{v} J] [HasProjections J]
  {r : I → J} {a b c : J} {s : a ⟶ b} {t : a ⟶ c}
  (cut : Cuts s t)
  {p p' : Spot r a} {q q' : Spot r b} {m m' : Spot r c}
  {X Y : MarkedDiagram r} {α : DerivedHom X Y}
  {S T : MarkedDG} {f : (Y.base.obj b).marked ⟶ S} {g : (Y.base.obj c).marked ⟶ T}

lemma transportsClass_joined (j₁ : Joined r cut p q m α) (j₂ : Joined r cut p' q' m' α)
    {i₁ jI k₁ l₁ i₂ jII k₂ l₂ x y}
    {v : (X.base.obj b).marked.dg.cohomHom i₁ jI} {w : S.dg.cohomHom k₁ l₁}
    {v' : (X.base.obj c).marked.dg.cohomHom i₂ jII} {w' : T.dg.cohomHom k₂ l₂}
    (h : TransportsClass (watch r b) q q' α f v w)
    (h' : TransportsClass (watch r c) m m' α g v' w')
    (u : (X.base.obj a).marked.dg.cohomHom x y) (n)
    (e : MapsToPair (X.base.split cut) u v v')
    (k : (watch r a).RepresentsImage p p' α (ArrowMonoid.tag u) n) :
    (f ⊗ₘ g).monoidMap ((MarkedDG.strict (Y.base.split cut)).monoidMap n) =
      ArrowMonoid.tag (MarkedDG.pair w w') :=
  (transportsClass_pair _ _ h h').tap
    ((k.move (splitEye _ _ _) (halve _ cut)).transport_endpoints j₁ j₂) e

end

lemma read_tag (N : MarkedDG) {i j k l} (a : N.dg.cohomHom i j)
    (e : k = i) (f : l = j) : ArrowMonoid.Represents k l (ArrowMonoid.tag a) := by
  subst k l
  exact ⟨a, rfl⟩

variable (s : A.Decomposable) (k : A.Key) (i : Fin 2 → A.withDisk.Label)
  (j : A.withDisk.Label)
  (p : SplitDirectEmbedding (A.withDisk.productChart (i 0)) (A.withDisk.productChart (i 1))
      (A.withDisk.productChart j))

lemma evaluatesClass_transportsClass
    (x y : Configuration D (A.withDisk.productChart j)) {v u}
    (e : EvaluatesClass m d (s.withDisk j) x y v u) :
    TransportsClass (surfaceEvaluation h k j) ((placedDisks x).spotWide k j)
      ((placedDisks y).spotWide k j)
      (m.atlasMap s k) (d.toCylinder (s.withDisk j)) (i := liftedLabel (s.withDisk j) x)
        (j := liftedLabel (s.withDisk j) y)
      (k := x.boundaryLabel) (l := y.boundaryLabel) v u where
  source_eq := c.imageMark_eq_liftedLabel (s.withDisk j) (placedDisks_nodes x)
  target_eq := c.imageMark_eq_liftedLabel (s.withDisk j) (placedDisks_nodes y)
  image_source_eq := d.imageMark_eq_boundaryLabel (s.withDisk j) (placedDisks_nodes x)
  image_target_eq := d.imageMark_eq_boundaryLabel (s.withDisk j) (placedDisks_nodes y)
  realizes_image h := by
    obtain ⟨_, f, g⟩ := e
    rw [m.classRelation_atlasRelation s k j] at f
    rw [h.unique f]
    exact g

variable (x y : Configuration D (A.withDisk.productChart (i 0)))
  (z t : Configuration D (A.withDisk.productChart (i 1)))
  (v : StrandClasses (s.withDisk (i 0)) x y) (w : StrandClasses (s.withDisk (i 1)) z t)

variable (u : x.span y) (r : z.span t)

abbrev pairClass (M : Marked h) := ArrowMonoid (M.base.obj (PlacementComparison.pair s i)).marked.dg

abbrev PairClassRelation : pairClass s i c.band → pairClass s i M → Prop :=
  (watch _ _).RepresentsImage (pairSpot k i x z) (pairSpot k i y t) (m.atlasMap s k)

lemma exists_pairClassRelation (a : PairClasses s i x y z t) :
    ∃ n, PairClassRelation m s k i x y z t (ArrowMonoid.tag a) n := by
  refine (watch _ _).representsImage_of_read (pairSpot k i x z) (pairSpot k i y t)
    (m.atlasMap s k) (m := ArrowMonoid.tag a) ?_
  exact read_tag (CE h _).marked a
    (labelAt_pairSpot s k i x z c) (labelAt_pairSpot s k i y t c)

abbrev namedSplit (M : Marked h) := MarkedDG.strict (M.base.split (tie s i))

abbrev pairedRealization := d.toCylinder (s.withDisk (i 0)) ⊗ₘ d.toCylinder (s.withDisk (i 1))

abbrev double :=
  MarkedDG.pair (X := (R.emptyBoundaryCategory h (A.withDisk.productChart (i 0)).cylinder).indexed)
  (Y := (R.emptyBoundaryCategory h (A.withDisk.productChart (i 1)).cylinder).indexed) u r

lemma pairedRealization_namedSplit (pv : EvaluatesClass m d (s.withDisk (i 0)) x y v u)
    (pw : EvaluatesClass m d (s.withDisk (i 1)) z t w r)
    (a : PairClasses s i x y z t) (e : MapsToPair (splitPaths s i h) a v w)
    (n : pairClass s i M) (f : PairClassRelation m s k i x y z t (ArrowMonoid.tag a) n) :
    (pairedRealization d s i).monoidMap ((namedSplit s i M).monoidMap n) =
      ArrowMonoid.tag (double i x y z t u r) := by
  have h := transportsClass_joined (AtlasContexts.tie i)
    (placedDisksJoined m s k i (placedDisks x) (placedDisks z))
    (placedDisksJoined m s k i (placedDisks y) (placedDisks t))
    (evaluatesClass_transportsClass m d s k (i 0) x y pv)
    (evaluatesClass_transportsClass m d s k (i 1) z t pw)
    (x := pairLabel s i x z) (y := pairLabel s i y t) a n e f
  exact h

abbrev mapPairPlacement (M : Marked h) :=
  MarkedDG.strict (M.base.map (active_pairPlacement s i j p))

lemma represents_family_motion
    (s : A.Decomposable) (k : A.Key) {B M : Marked h}
    (α : DerivedHom (localWide s k B) (localWide s k M))
    {x y : AtlasContexts A.withDisk} {f : x ⟶ y} (hf : Active f)
    {p q : Spot (diskWordContextWide h k) x} {a b}
    (e : (watch _ _).RepresentsImage p q α a b) :
    (watch _ _).RepresentsImage (transport _ hf p) (transport _ hf q) α
      ((MarkedDG.strict (B.base.map ((atlasInclusion s.withDisk).active hf))).monoidMap a)
      ((MarkedDG.strict (M.base.map ((atlasInclusion s.withDisk).active hf))).monoidMap b) :=
  Evaluation.RepresentsImage.move (watch _ _) (MarkedDiagram.act _ hf) e

lemma classRelation_pairPlacement {B : Marked h} (m : MarkedComparison B M)
    (a : pairClass s i B) (n : pairClass s i M)
    (f : (watch _ _).RepresentsImage (pairSpot k i x z) (pairSpot k i y t) (m.atlasMap s k) a n)
    (d : SurfaceClasses B (s.withDisk j))
    (q : (mapPairPlacement s i j p B).monoidMap a = d) :
    m.ClassRelation (s.withDisk j) (placedDisks (x.join p z)) (placedDisks (y.join p t))
      d ((mapPairPlacement s i j p M).monoidMap n) := by
  rw [← q, m.classRelation_atlasRelation s k j, placedDisks_join, placedDisks_join]
  unfold MarkedComparison.AtlasRelation
  rw [← placedDisksSpot_pairPlacement, ← placedDisksSpot_pairPlacement]
  exact represents_family_motion s k (m.atlasMap s k) (AtlasContexts.binaryPlacement_active i j p) f

lemma pairClassRelation_join
    (a : PairClasses s i x y z t) (n : pairClass s i M)
    (f : PairClassRelation m s k i x y z t (ArrowMonoid.tag a) n)
    (d : JoinedClasses s i j p x y z t)
    (q : MapsToClass (send h (active_pairPlacement s i j p)) a d) :
    m.ClassRelation (s.withDisk j) (placedDisks (x.join p z)) (placedDisks (y.join p t))
      (ArrowMonoid.tag d) ((mapPairPlacement s i j p M).monoidMap n) := by
  exact classRelation_pairPlacement s k i j p x y z t m (ArrowMonoid.tag a) n f
    (ArrowMonoid.tag d) q

lemma evaluatesClass_join
    (pv : EvaluatesClass m d (s.withDisk (i 0)) x y v u)
    (pw : EvaluatesClass m d (s.withDisk (i 1)) z t w r)
    (a : PairClasses s i x y z t) (e : MapsToPair (splitPaths s i h) a v w)
    (g : JoinedClasses s i j p x y z t)
    (q : MapsToClass (send h (active_pairPlacement s i j p)) a g) :
    EvaluatesClass m d (s.withDisk j) (x.join p z) (y.join p t) g
      ((R.binaryOp (p.two R h)).mapCohomology₂ u r) := by
  let k := A.base
  obtain ⟨n, f⟩ := exists_pairClassRelation m s k i x y z t a
  refine ⟨_, pairClassRelation_join m s k i j p x y z t a n f g q, ?_⟩
  have b := pairedRealization_namedSplit m d s k i x y z t v w u r pv pw a e n f
  erw [← MarkedDG.comp_monoidMap, d.binary s.withDisk i j p, MarkedDG.comp_monoidMap,
      MarkedDG.comp_monoidMap,
    b, MarkedDG.Hom.monoidMap_tag]
  rfl

include s in
lemma evaluateClass_pairPlacement (ρ) (a b a' b') :
    evaluateClass m d ρ (x.join p z) (y.join p t)
      ((R.binaryOp (p.two R h)).mapCohomology₂ u r) (Fin.append a a') (Fin.append b b') =
    evaluateClass m d (p.l.pull ρ) x y u a b * evaluateClass m d (p.r.pull ρ) z t r a' b' := by
  obtain ⟨v, g, pv, pg, e⟩ := evaluateRepresentation_join s i j p x y z t
    (strandMap m d (s.withDisk (i 0)) x y u)
    (strandMap m d (s.withDisk (i 1)) z t r)
  have q := evaluatesClass_join m d s i j p x y z t _ _ _ _
    (evaluates_strandMap m d _ x y u) (evaluates_strandMap m d _ z t r) v pv g pg
  rw [evaluateClass_of_evaluatesClass m d (s.withDisk j) _ _ _ _ g (by
    erw [level_join m d (s.withDisk (i 0)) (s.withDisk (i 1)) x y z t p u r]
    exact q)]
  rw [e, evaluateClass_eq m d (s.withDisk (i 0)), evaluateClass_eq m d (s.withDisk (i 1))]

end Holonomy.PlacementComparison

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

private def tripleAtlas (F G J : ProductChart) : Atlas :=
  ⟨Option Bool, fun s => Option.casesOn s J (fun b => cond b G F)⟩

lemma evaluateClass_join {J : ProductChart} (f : F.Decomposable) (g : G.Decomposable)
    (j : J.Decomposable)
    (p : SplitDirectEmbedding F G J) (ρ) (x y : Configuration D F) (z t : Configuration D G)
    (u : x.span y) (v : z.span t) (a b a' b') :
    evaluateClass m d ρ (x.join p z) (y.join p t)
      ((R.binaryOp (p.two R h)).mapCohomology₂ u v) (Fin.append a a') (Fin.append b b') =
    evaluateClass m d (p.l.pull ρ) x y u a b * evaluateClass m d (p.r.pull ρ) z t v a' b' := by
  let A := tripleAtlas F G J
  have s : A.Decomposable := by
    rintro (_|(_|_))
    · exact j
    · exact f
    · exact g
  let i := fun b : Fin 2 => A.send (some (b == 1))
  exact evaluateClass_pairPlacement m d s i (A.send none) p x y z t u v ρ a b a' b'

variable (e : WordFormula m d)

def reader : HolonomyReader D where
  read := evaluateClass m d
  map_id := evaluateClass_one m d
  map_comp := evaluateClass_comp m d
  degreeBound s x y := (comparisonWitness_degreeZeroComparison m d s x y).degreeBound
  graded := evaluateClass_graded m d
  faithful := evaluateClass_faithful m d
  admissible := evaluateClass_admissible m d
  full := evaluateClass_full m d
  map_word := evaluateClass_seed m d e
  map_embedding := evaluateClass_shift m d
  map_tensor := evaluateClass_join m d

theorem reader_readsComparison : ReadsComparison m d (reader m d e) where
  disk ρ _ _ x y a b v u h :=
    evaluateClass_evaluatesClass m d disk_decomposable ρ x y u v ((evaluatesClass_diskAgreement m d a b v u).mpr h)
  wide s k i ρ _ _ x y a b v u h :=
    evaluateClass_evaluatesClass m d (s.withDisk i) ρ x y u v ((evaluatesClass_atlasAgreement m d s k i a b v u).mpr h)

end Holonomy.PlacementComparison

end

end OAI.Geometry.ExoticSphere
