import OAI.CategoryTheory.DG.PointedDiagrams
import OAI.Geometry.ExoticSphere.Excision.BinaryTransport
import OAI.Geometry.ExoticSphere.Holonomy.DiskReflection
import OAI.Geometry.ExoticSphere.Holonomy.PlacedLabels
import OAI.Geometry.ExoticSphere.Holonomy.SurfaceDiagram

/-!
Transporting tuple labels along embeddings defines the disk-generated surface diagram and its phase
erasure.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Holonomy.SurfaceContexts

open _root_.CategoryTheory OAI.CategoryTheory.DG Skein.EnhancedSewing Skein.PhasedTangle
  Skein.SpatialAlgebra
open Set StrandPlacement

variable {x y : SurfaceContexts} {h : PhaseMode}

section

variable (v : nonemptyWord h → PhasedTangle (nil h disk.cylinder))

abbrev tupleLabels (s : DiskWords h) : SectionLabels (diskTuple h s) h :=
  fun i => wireSection disk Topology.Prism.unit (v (s.word i))

lemma pushLabels_drop {s t : DiskWords h} (p : s.Subsequence t) :
    pushLabels p.underlyingMap (tupleLabels v s) = tupleLabels v t := by
  have e : (cylinderMap h).map p.underlyingMap =
      ((cylinderMap h).obj (diskTuple h s)).pick p.index p.mono.injective :=
    Index.ext rfl fun j => DisjointFamily.inducedOperation_var (fun _ : Fin s.n => disk) (p.index j)
  rw [pushLabels, e]
  exact funext fun j => congrArg (wireSection disk Topology.Prism.unit ∘ v) (p.words j)

abbrev labelPlacement (a : Holonomy.PlacedLabels h x) : SectionLabels x h :=
  pushLabels a.f (tupleLabels v a.s)

lemma labelPlacement_root (s : DiskWords h) :
    labelPlacement v (.root s) = tupleLabels v s :=
  pushLabels_id _

lemma labelPlacement_image (g : x ⟶ y) (a : Holonomy.PlacedLabels h x) :
    labelPlacement v (PlacedLabels.image g a) = pushLabels g (labelPlacement v a) := by
  obtain ⟨p, e⟩ := PlacedLabels.sent g a
  rw [labelPlacement, labelPlacement, ← pushLabels_comp, e, pushLabels_comp, pushLabels_drop]

end

section seat

variable {ι : Type} {F : ι → ProductChart} {G : ProductChart}

/-- The whole wire, including phase, placed without gauge. -/
structure PlacedLabels (d : ∀ i, FiberEmbedding (F i).surface G.surface)
    (a : ∀ i, PhasedTangle (nil h (F i).cylinder)) (b : PhasedTangle (nil h G.cylinder)) : Prop
    extends Placement d a b where
  compatible : Clean d
  phase (i) : b.phase ∘ (into (F i) G (d i)).f = (a i).phase
  out_phase (z) (hz : z ∉ ⋃ i, range (into (F i) G (d i)).f) : b.phase z = 1

lemma PlacedLabels.covered {d : ∀ i, FiberEmbedding (F i).surface G.surface}
    {a : ∀ i, PhasedTangle (nil h (F i).cylinder)} {b : PhasedTangle (nil h G.cylinder)}
    (w : SurfaceContexts.PlacedLabels d a b) (z) (hz : InSupport b z) :
    ∃ i, z ∈ range (into (F i) G (d i)).f :=
  mem_iUnion.mp (by_contradiction fun he =>
    hz.elim (fun hw => hw (w.out z he)) (fun hu => hu (w.out_phase z he)))

lemma seated_of_op
    {d : ∀ i, FiberEmbedding (F i).surface G.surface} (c : Clean d)
    (w : Insertion (fun i => site (nil h (F i).cylinder)) (site (nil h G.cylinder)))
    (legs : ∀ i, w.placements i = into (F i) G (d i))
    (mist : w.insert (fun _ => decoratedTangle emptyTangle) = decoratedTangle emptyTangle)
    {a : ∀ i, PhasedTangle (nil h (F i).cylinder)} {b : PhasedTangle (nil h G.cylinder)}
    (out : w.insert (fun i => decoratedTangle (a i)) = decoratedTangle b) :
    SurfaceContexts.PlacedLabels d a b where
  toPlacement := placement_op w legs mist out
  compatible := c
  phase i := by
    funext z
    rw [← legs]
    have r : w.gauges i z = 1 := by
      rw [w.gauges_eq_ratio (fun _ => decoratedTangle emptyTangle), mist]
      exact div_one _
    rw [w.gauges_eq_ratio (fun i => decoratedTangle (a i)), out] at r
    exact div_eq_one.mp r
  out_phase z hz := by
    change (decoratedTangle b).phase z = (decoratedTangle (emptyTangle (M := G.cylinder)
          (h := h))).phase z
    rw [← out, ← mist]
    exact congrArg Fiber.phase (w.insert_eq_off _ _ (by simpa only [mem_compl_iff, legs] using hz))

lemma PlacedLabels.of_subset {d : ∀ i, FiberEmbedding (F i).surface G.surface}
    {a : ∀ i, PhasedTangle (nil h (F i).cylinder)} {b : PhasedTangle (nil h G.cylinder)}
    (s : Set ι) (all : ∀ i, i ∈ s)
    (w : SurfaceContexts.PlacedLabels (F := F ∘ Subtype.val) (fun i : s => d i)
        (fun i => a i.val) b) :
    SurfaceContexts.PlacedLabels d a b where
  «over» i := w.over ⟨i, all i⟩
  phase i := w.phase ⟨i, all i⟩
  compatible := fun {i j} n => w.compatible (i := ⟨i, all i⟩) (j := ⟨j, all j⟩)
    (fun e => n (congrArg Subtype.val e))
  out z hz := w.out z (fun h =>
    let ⟨_, hi⟩ := mem_iUnion.mp h
    hz (mem_iUnion.mpr ⟨_, hi⟩))
  out_phase z hz := w.out_phase z (fun h =>
    let ⟨_, hi⟩ := mem_iUnion.mp h
    hz (mem_iUnion.mpr ⟨_, hi⟩))

end seat

/-- Evaluate a page at any slot and point. -/
abbrev labelAt (n : SectionLabels x h) (i : x.fiber.Pos) (p : x.base.unop) :=
  readWire (x.productChart i) p (n i)

lemma pushLabels_seated_slot (f : x ⟶ y) (n : SectionLabels x h)
    (j : y.fiber.Pos) (p : y.base.unop) :
    SurfaceContexts.PlacedLabels (F := x.productChart ∘ Subtype.val)
      (fun i : (disjointFamily f j).support => ((disjointFamily f j).atVar i i.prop).embedding p)
      (fun i => labelAt n i (f.base.unop p))
      (labelAt (pushLabels f n) j p) := by
  refine seated_of_op ?_ (((disjointFamily f j).inducedOperation h).op p) (fun _ => rfl) ?_ rfl
  · intro i k n
    exact (disjointFamily f j).disjointImages (Subtype.val_injective.ne n) _ _ p
  · exact (vacuumOperation h ((disjointFamily f j).mux p)).insert_inputs

lemma pushLabels_seated (f : x ⟶ y) (n : SectionLabels x h)
    (j : y.fiber.Pos) (p : y.base.unop)
    (all : ∀ i, OAI.CategoryTheory.DG.slotMap f i = some j) :
    SurfaceContexts.PlacedLabels (F := x.productChart)
      (fun i => (embeddingFamily f (all i)).embedding p)
      (fun i => labelAt n i (f.base.unop p))
      (labelAt (pushLabels f n) j p) :=
  .of_subset (disjointFamily f j).support (fun i => hits (all i)) (pushLabels_seated_slot ..)

lemma labelPlacement_seated (v : nonemptyWord h → PhasedTangle (nil h disk.cylinder))
    (a : Holonomy.PlacedLabels h x) (j : x.fiber.Pos) (p : x.base.unop)
    (all : ∀ i, OAI.CategoryTheory.DG.slotMap a.f i = some j) :
    SurfaceContexts.PlacedLabels (F := fun _ : Fin a.s.n => disk)
      (fun i => (embeddingFamily a.f (all i)).embedding p)
      (fun i => v (a.s.word i))
      (labelAt (labelPlacement v a) j p) :=
  pushLabels_seated a.f (tupleLabels v a.s) j p all

end Holonomy.SurfaceContexts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG Skein.SpatialAlgebra Skein.EnhancedSewing AnnularWords
attribute [local instance] DGCat.relativeDK
set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option maxHeartbeats 45000

variable {S : PhasePair}

abbrev DiskModels (R : S.Reflection) :=
  DiskComparisons (Excision.Monodromy.liftFamily R) R.forgetfulTransport

variable {R : S.Reflection} (P : DiskModels R) (h : PhaseMode)

abbrev letter (b : nonemptyWord h) := (P.diskModels h).words.obj b.val

open SurfaceContexts

def assignCylinderLabels :
    PlacedLabels.labelDiagram h ⟶ (SplitDiagram.objects _).obj (cylinderDiagram S h) where
  app x := ↾(labelPlacement (letter P h))
  natural k := by
    apply ConcreteCategory.hom_ext
    intro a
    change labelPlacement _ (a.push k) = pushLabels _ _
    rw [← PlacedLabels.image_active, labelPlacement_image]
    rfl
  unit _ := rfl
  split _ := by
    apply ConcreteCategory.hom_ext
    intro a
    exact Prod.ext (labelPlacement_image _ _ _).symm (labelPlacement_image _ _ _).symm

def diskGeneratedDiagram := (cylinderDiagram S h).relabel (assignCylinderLabels P h)

def forgetDiskLabels : diskGeneratedDiagram P h ⟶ cylinderDiagram S h :=
  (cylinderDiagram S h).relabelMap _

theorem forgetDiskLabels_ff (x) : DGCat.QuasiFullyFaithful ((forgetDiskLabels P h).app x) :=
  fun _ _ => Algebra.BigradedComplex.CochainMap.quasiIso_id _

theorem y_segal : (diskGeneratedDiagram P h).Segal := by
  intro x a b p q c
  constructor
  · refine DGCat.QuasiFullyFaithful.left ?_ ((forgetDiskLabels_ff P h a).tensor
        (forgetDiskLabels_ff P h b))
    rw [← (forgetDiskLabels P h).split]
    exact (forgetDiskLabels_ff P h x).comp (cylinderDiagram.segal S h c).1

  · rintro ⟨u, v⟩
    obtain ⟨w, rfl, rfl⟩ := PlacedLabels.cut_surj c u v
    exact ⟨w, .refl _ _⟩

section

open AtlasContexts
variable {A : Atlas}

lemma here_of_ff {X Z : SplitDiagram (AtlasContexts A) DGCat} (a : X ⟶ Z)
    (h : ∀ x, DGCat.QuasiFullyFaithful (a.app x))
    (z : (contextEnvironment A).IsLocal Z.activeCat) :
    (contextEnvironment A).IsLocal X.activeCat := by
  have t (x : AtlasContexts A) (r : Topology.Prism.unit ⟶ x.prism) :
      WeakEq (X.map (active_step x r)) := by
    constructor
    · refine DGCat.QuasiFullyFaithful.left ?_ (h _)
      rw [a.natural]
      exact (h x).comp (((here_iff _).mp z r.op x.fiber).1)
    · let y := x.atP Topology.Prism.unit
      let s := Topology.Prism.const x.prism Topology.Prism.unit.point
      have e : y.step s ≫ x.step r = 𝟙 _ :=
        (step_step y s r).trans (by
          rw [show r ≫ s = 𝟙 _ from Topology.Prism.ext fun _ => Topology.Prism.unit_eq ..]
          rfl)
      have p : X.map (active_step y s) ≫ X.map (active_step x r) = 𝟙 _ := by
        rw [← X.map_comp]
        simpa only [e] using X.map_id y
      intro i
      refine ⟨(X.map (active_step y s)).obj i, ?_⟩
      rw [show (X.map (active_step x r)).obj _ = i from congrArg (fun g => g.obj i) p]
      exact .refl _ _

  have e (x : AtlasContexts A) (Q : Topology.Prism) (r : Q ⟶ x.prism) :
      WeakEq (X.map (active_step x r)) := by
    let s : Topology.Prism.unit ⟶ Q := Topology.Prism.const _ Q.point
    apply (WeakEq.left (t (x.atP Q) s)).mp
    rw [← X.map_comp]
    simpa only [step_step] using t x (s ≫ r)
  exact (here_iff _).mpr (fun {_ _} r x => e ⟨_, x⟩ _ r.unop)

lemma y_here (s : A.Decomposable) :
    (contextEnvironment A).IsLocal (restrictToAtlas s (diskGeneratedDiagram P h)).activeCat :=
  here_of_ff ((atlasRestriction s).map (forgetDiskLabels P h)) (fun _ => forgetDiskLabels_ff P h _)
    (cylinderDiagram.restrictToAtlas_here S h s)

end

abbrev realizationMap {F : ProductChart} (s : F.Decomposable) :
    (diskGeneratedDiagram P h).obj (singleContext s) ⟶
      (cylinderDiagram.emptyBoundaryFiber S h F.cylinder).toCategory :=
  (forgetDiskLabels P h).app (singleContext s) ≫ cylinderDiagram.evaluate S h s

lemma realizationMap_ff {F : ProductChart} (s : F.Decomposable) :
    DGCat.QuasiFullyFaithful (realizationMap P h s) :=
  (forgetDiskLabels_ff P h _).comp (WeakEq.iso (cylinderDiagram.evaluate S h s)).1

lemma dimPage_letPage (s : DiskWords .lifted) :
    SurfaceContexts.eraseLabels (tupleLabels (letter P .lifted) s) =
      tupleLabels (letter P .bare) s.erase := by
  funext i
  apply ObjectFamily.ext
  intro _
  exact congrArg Skein.PhasedTangle.decoratedTangle (P.compatibleErasure.word_compatibility _)

lemma dimPage_inscribe {x : SurfaceContexts} (a : Holonomy.PlacedLabels .lifted x) :
    SurfaceContexts.eraseLabels (labelPlacement (letter P .lifted) a) =
      labelPlacement (letter P .bare) a.erase := by
  rw [labelPlacement, eraseLabels_pushLabels, dimPage_letPage]

def eraseLabels : diskGeneratedDiagram P .lifted ⟶ diskGeneratedDiagram P .bare :=
  SplitDiagram.relabelLift _ (assignCylinderLabels P _) (forgetDiskLabels P .lifted ≫
      cylinderDiagram.erasePhase _ _) (PlacedLabels.forgetPhase .lifted)
    (SplitDiagram.Hom.ext (funext fun _ =>
      ConcreteCategory.hom_ext _ _ (fun _ => (dimPage_inscribe P _).symm)))

lemma eraseLabels_forgetDiskLabels :
    Holonomy.eraseLabels P ≫ forgetDiskLabels P .bare = forgetDiskLabels P .lifted ≫
      cylinderDiagram.erasePhase S .lifted :=
  SplitDiagram.relabelLift_map ..

lemma eraseLabels_app (x) :
    (Holonomy.eraseLabels P).app x ≫ (forgetDiskLabels P .bare).app x =
    (forgetDiskLabels P .lifted).app x ≫ (cylinderDiagram.erasePhase S .lifted).app x :=
  congrArg (fun f => f.app x) (eraseLabels_forgetDiskLabels P)

lemma eraseLabels_realizationMap {F : ProductChart} (s : F.Decomposable) :
    (Holonomy.eraseLabels P).app (singleContext s) ≫ realizationMap P .bare s =
    realizationMap P .lifted s ≫ S.down (nil .lifted F.cylinder) := by
  rw [realizationMap, realizationMap, ← assoc, eraseLabels_app, assoc, assoc,
      cylinderDiagram.evaluate_erasePhase]

end Holonomy

end

end OAI.Geometry.ExoticSphere
