import OAI.CategoryTheory.DG.MoritaDescent
import OAI.CategoryTheory.DG.PresheafRealization
import OAI.CategoryTheory.GroupoidCoefficients.FunctionExcision
import OAI.CategoryTheory.GroupoidCoefficients.MatrixEvaluation
import OAI.Geometry.ExoticSphere.Holonomy.HeightResolution
import OAI.Geometry.ExoticSphere.Holonomy.TotalComplex
import OAI.Topology.PrismDescent.Refinement

/-!
Two disjoint families of transverse levels provide compatible refinements for the base change of
slot diagrams.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG
open _root_.CategoryTheory Category Functor
open _root_.OAI.CategoryTheory.DG.DGCat

namespace BeckChevalley

/-- A generating pair of families, with `BeckChevalley` common sources. If postcomposing both
families with the same arrow still gives `BeckChevalley`, then the arrow is quasi-fully
faithful. -/
theorem qff_of_families
    {I J : Type*} {D : I → DG.DGCat} {E : J → DG.DGCat} {A : I → J → DG.DGCat} {X Y : DG.DGCat}
    {s : ∀ i j, A i j ⟶ D i} {t : ∀ i j, A i j ⟶ E j}
    {u : ∀ i, D i ⟶ X} {v : ∀ j, E j ⟶ X} {f : X ⟶ Y}
    (w : ∀ i j, BeckChevalley (s i j) (t i j) (u i) (v j))
    (p : ∀ i j, BeckChevalley (s i j) (t i j) (u i ≫ f) (v j ≫ f))
    (d : X.bundled.Generates (fun x : (Σ i, (D i).Obj) => (u x.1).obj x.2))
    (e : X.bundled.Generates (fun x : (Σ j, (E j).Obj) => (v x.1).obj x.2)) :
    QuasiFullyFaithful f := by
  apply (diag_qff_iff _).mp
  refine cancel_vert_family (fun i => id_horiz (u i)) ⟨rfl⟩ (fun i => ?_) d
  rw [comp_id]
  refine cancel_horiz_family (w i) ⟨id_comp _⟩ (fun j => ?_) e
  rw [comp_id]
  exact p i j

variable {J : Type*} [Category* J] {A D E X : J}
  {P Q : J ⥤ DG.DGCat}
  {s : A ⟶ D} {t : A ⟶ E} {u : D ⟶ X} {v : E ⟶ X}
  (w : CommSq s t u v) (f : P ⟶ Q)

include w

theorem natural_iff
    (a : MoritaEquivalence (f.app A)) (d : MoritaEquivalence (f.app D))
      (e : MoritaEquivalence (f.app E))
    (x : MoritaEquivalence (f.app X)) :
    BeckChevalley (P.map s) (P.map t) (P.map u) (P.map v) ↔
      BeckChevalley (Q.map s) (Q.map t) (Q.map u) (Q.map v) :=
  BeckChevalley.morita_iff (w.map P) (w.map Q) a d e x
    (f.naturality s) (f.naturality t) (f.naturality u) (f.naturality v)

theorem natural_post
    (a : MoritaEquivalence (f.app A)) (d : MoritaEquivalence (f.app D))
      (e : MoritaEquivalence (f.app E))
    (h : BeckChevalley (Q.map s) (Q.map t) (Q.map u) (Q.map v)) :
    BeckChevalley (P.map s) (P.map t) (P.map u ≫ f.app X) (P.map v ≫ f.app X) :=
  (BeckChevalley.morita_iff
    ⟨by rw [← assoc, (w.map P).w, assoc]⟩ (w.map Q)
    a d e (dk_iso (𝟙 _)).morita
    (f.naturality s) (f.naturality t)
    (by rw [comp_id, f.naturality]) (by rw [comp_id, f.naturality])).mpr h

end BeckChevalley

theorem ess_outer {A B C D : DG.DGCat} {s : A ⟶ B} {t : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D}
    (e : s ≫ u = t ≫ v) (h : EssSurjH₀ s) (g : EssSurjH₀ u) :
    EssSurjH₀ v := by
  intro y
  obtain ⟨x, r⟩ := g y
  obtain ⟨a, p⟩ := h x
  have q : D.bundled.Isomorphic ((s ≫ u).obj a) y :=
    (BigradedDG.Morita.BundledCategory.Isomorphic.map (quasiFunctor u) p).trans r
  rw [e] at q
  exact ⟨t.obj a, q⟩

end CategoryTheory.DG

namespace Geometry.ExoticSphere.Holonomy
open Manifold.Gluing
open OAI.CategoryTheory.DG _root_.CategoryTheory Category Functor OAI.CategoryTheory.DG.DGCat
open scoped SumGroupoid
open HeightCuts Skein.CollaredCut

variable {A : Atlas}

structure BaseChange (s : A.withDisk.Decomposable) (X : ActiveContexts A.withDisk ⥤ DGCat) :
    Prop where
  bc {a d e x : ActiveContexts A.withDisk} {i : a ⟶ d} {j : a ⟶ e} {u : d ⟶ x} {v : e ⟶ x}
    (sq : CommSq i j u v)
    (w : CategoryTheory.GroupoidCoefficients.ThinPushout (pushGroupoids s i) (pushGroupoids s j) (pushGroupoids s u) (pushGroupoids s v)) :
    BeckChevalley (X.map i) (X.map j) (X.map u) (X.map v)
  ess {a b} (f : a ⟶ b) [(pushGroupoids s f).EssSurj] : EssSurjH₀ (X.map f)

attribute [local instance] DGCat.relativeDK

namespace BaseChange

variable {s : A.withDisk.Decomposable}
    {X Y : ActiveContexts A.withDisk ⥤ DGCat}

theorem transfer (h : Holonomy.BaseChange s X)
    (f : X ⟶ Y) (w : WeakEq f) :
    Holonomy.BaseChange s Y where
  bc sq q :=
    (BeckChevalley.natural_iff sq f (DKEquivalence.morita (w _)) (DKEquivalence.morita (w _))
      (DKEquivalence.morita (w _)) (DKEquivalence.morita (w _))).mp (h.bc sq q)
  ess g _ := ess_outer (f.naturality g) (h.ess g) (show DKEquivalence _ from w _).2

private theorem exists_disjoint_infinite_sets :
    ∃ U V : Set Band, U.Infinite ∧ V.Infinite ∧ Disjoint U V := by
  have : Infinite Band := Set.infinite_univ_iff.mp infinite_band
  let e := Infinite.natEmbedding Band
  refine ⟨Set.range (fun n => e (2*n)), Set.range (fun n => e (2*n+1)),
    Set.infinite_range_of_injective (fun _ _ h => by have := e.injective h; omega),
    Set.infinite_range_of_injective (fun _ _ h => by have := e.injective h; omega),?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨n, rfl⟩ ⟨m, h⟩
  have := e.injective h
  omega

variable {U V : Set Band}

private theorem separate (d : Disjoint U V) (r : ScalesIn U) (t : ScalesIn V) :
    Disjoint (cuts r.cutScale) (cuts t.cutScale) :=
  d.mono (Set.range_subset_iff.mpr r.mem) (Set.range_subset_iff.mpr t.mem)

variable {l : A.withDisk.Label} (B : HeightCuts A l)
    (h : Holonomy.BaseChange s Y) (f : X ⟶ Y)
    (w : ∀ t, DKEquivalence (f.app (B.patchDiagram.obj t)))

include h w

private theorem covers (r : CutScale) :
    EssSurjH₀ (f.app (singleSurface A l)) := by
  have : (pushGroupoids s (B.patchInclusion.app r)).EssSurj := by
    constructor
    intro y
    obtain ⟨x, ⟨p⟩⟩ := B.hits_patchInclusion s r y
    exact ⟨x, ⟨asIso p⟩⟩
  exact ess_outer (f.naturality (B.patchInclusion.app r)).symm (w r).2
    (h.ess (B.patchInclusion.app r))

private theorem baseChange_levels (r t : CutScale) (d : Disjoint (cuts r) (cuts t)) :
    BeckChevalley (X.map ((B.line r).app t)) (X.map ((B.refinementMap r).app t))
      (X.map (B.patchInclusion.app r) ≫ f.app _)
      (X.map (B.patchInclusion.app t) ≫ f.app _) :=
  BeckChevalley.natural_post ⟨B.final_square r t⟩ f
    (w _).morita (w _).morita (w _).morita
    (h.bc ⟨B.final_square r t⟩ (B.weave_final s r t d))

private theorem initial (r : CutScale) {t t' : CutScale} (a : t ⟶ t')
    (d : Disjoint (cuts r) (cuts t)) :
    BeckChevalley (X.map (B.patchDiagram.map ((merge r).map a)))
      (X.map ((B.refinementMap r).app t))
      (X.map ((B.refinementMap r).app t'))
      (X.map (B.patchDiagram.map a)) :=
  (BeckChevalley.natural_iff ⟨(B.refinementMap r).naturality a⟩ f
    (w _).morita (w _).morita (w _).morita (w _).morita).mpr
    (h.bc ⟨(B.refinementMap r).naturality a⟩ (B.weave_refinementMap s r a d))

variable [ExtendsLeft DGCat] [PointwiseConservative DGCat] [Finality DGCat]
  [HasPresheafModels DGCat]
    [Topology.PrismDescent.Descent] [BaseChangeAxioms]
    (wx : ExtendedFromDisk A X)

include wx

private theorem baseChange_cutScales (v : V.Infinite) (d : Disjoint U V)
    (r : ScalesIn U) (t : ScalesIn V) :
    BeckChevalley (X.map ((B.line r.cutScale).app t.cutScale))
      (X.map ((B.refinementMap r.cutScale).app t.cutScale))
      (X.map (B.patchInclusion.app r.cutScale))
      (X.map (B.patchInclusion.app t.cutScale)) :=
  BaseChangeAxioms.colim
    (whiskerLeft (ScalesIn.incl V) (whiskerRight (B.refinementMap r.cutScale) X))
    (fun {i _} g =>
      initial B h f w r.cutScale ((ScalesIn.incl V).map g) (separate d r i))
    (B.colimit_line_sub (extendsFromDisk wx) v r.cutScale)
    (B.colimit_patchInclusion_sub (extendsFromDisk wx) v)
    (X.map (B.patchInclusion.app r.cutScale))
    (fun i => CommSq.map X ⟨B.final_square r.cutScale i.cutScale⟩)
    t

private theorem peak_dk :
    DKEquivalence (f.app (singleSurface A l)) := by
  obtain ⟨U, V, u, v, d⟩ := exists_disjoint_infinite_sets
  exact ⟨BeckChevalley.qff_of_families (baseChange_cutScales B h f w wx v d)
      (fun r t => baseChange_levels B h f w r.cutScale t.cutScale (separate d r t))
      (BaseChangeAxioms.generates (B.colimit_patchInclusion_sub (extendsFromDisk wx) u))
      (BaseChangeAxioms.generates (B.colimit_patchInclusion_sub (extendsFromDisk wx) v)),
    covers B h f w (CutScale.one u.nonempty.some)⟩

omit w

/-- The comparison criterion on whole slots. -/
theorem dk_sphere (l : A.withDisk.Label)
    (g : WeakEq (whiskerLeft (DiskInclusion A) f)) :
    DKEquivalence (f.app ⟨AtlasContexts.singleContext A.withDisk l⟩) := by
  let B : HeightCuts A l := ⟨Classical.choice (s l), Function.Embedding.refl _⟩
  exact peak_dk B h f (fun t => g (B.diskSurfaceContexts t)) wx

omit wx

theorem reaches_atlasContexts : DiskEquivalenceCriterion A Y :=
  fun _ _ z a x e g l => dk_sphere (transfer h a e) z x l g

end BaseChange
end Geometry.ExoticSphere.Holonomy

end

end OAI

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
open OAI.CategoryTheory.DG _root_.CategoryTheory OAI.CategoryTheory.GroupoidCoefficients
  OAI.RepresentationTheory.Graded Skein.EnhancedSewing HeightCuts
attribute [local instance] DGCat.relativeDK

variable {P N : Type} [Group P] [Group N]
  {S : DilationGroup P} {R : DilationGroup N} {h : PhaseMode}
  {D : GroupoidSystem S} {B : GroupSplitting h S R}
  {A : Atlas}

private theorem restrictToAtlas_etching (s : A.Decomposable) (D : GroupoidSystem S)
    (B : GroupSplitting h S R)
    (k : D.Monoidal) :
    restrictToAtlas s (D.dgDiagram B SurfaceContexts.pathGroupoids k) =
      D.dgDiagram B (pathGroupoids s) k :=
  D.weightedDGDiagram_pull B SurfaceContexts.pathGroupoids k (D.allowsIdentity _) (atlasInclusion s)

private theorem etching_step (s : A.Decomposable) (fine : D.HasExcision B)
    (k : D.Monoidal) (x : AtlasContexts A) {P : Topology.Prism} (r : P ⟶ x.prism) :
    WeakEq ((D.dgDiagram B (pathGroupoids s) k).map (AtlasContexts.active_step x r)) := by
  rw [GroupoidSystem.dgDiagram_map]
  have : ((pathGroupoids s).forwardMap (AtlasContexts.active_step x r)).IsEquivalence :=
    AtlasContexts.along_step_equiv s x r
  exact fine.dk _

private theorem etching_send (D : GroupoidSystem S) (B : GroupSplitting h S R) (s : A.Decomposable)
    (k : D.Monoidal) {x y : ActiveContexts A} (f : x ⟶ y) :
    (D.dgDiagram B (pathGroupoids s) k).activeCat.map f =
      D.mapCategory B ((pathGroupoids s).forwardMap f.active) :=
  D.dgDiagram_map B (pathGroupoids s) k f.active

theorem baseChange_etching (s : A.withDisk.Decomposable) (fine : D.HasExcision B)
    (k : D.Monoidal) :
    Holonomy.BaseChange s (D.dgDiagram B (pathGroupoids s) k).activeCat where
  bc _ w := by
    rw [etching_send, etching_send, etching_send, etching_send]
    apply fine.bc
    exact w
  ess f e := by
    rw [etching_send]
    have : ((pathGroupoids s).forwardMap f.active).EssSurj := e
    exact fine.ess _

variable [AdmitsExtension DGCat]

theorem extendedFromDisk_etching (s : A.withDisk.Decomposable) (fine : D.HasExcision B)
    (k : D.Monoidal) :
    ExtendedFromDisk A (restrictToAtlas s (D.dgDiagram B SurfaceContexts.pathGroupoids
          k)).activeCat := by
  let := Topology.PrismDescent.descent
  rw [restrictToAtlas_etching]
  refine DiskEquivalenceCriterion.extendedFromDisk _
    (baseChange_etching s fine k).reaches_atlasContexts ?_ ?_
  · rw [here_iff]
    intro i j f a
    exact etching_step s fine k ⟨i, a⟩ f.unop
  · exact D.weightedDGDiagram_segal B (pathGroupoids s) k (D.allowsIdentity _)

theorem extendedFromDisk_caldera (s : A.withDisk.Decomposable) (B : GroupSplitting h S R) :
    ExtendedFromDisk A (restrictToAtlas s (functionDiagram B SurfaceContexts.pathGroupoids
          (NowhereZero.none _))).activeCat :=
  extendedFromDisk_etching s (functionSystem_excision (functionSystem_reaches B))
    (functionSystem_monoidal S)

theorem extensionHypotheses : ExtensionHypotheses where
  wide_framePaths s h := extendedFromDisk_caldera s.withDisk (frameGroupSplitting h)
  wide_jetPaths s := extendedFromDisk_caldera s.withDisk jetGroupSplitting
  wide_etching s fine k := extendedFromDisk_etching s.withDisk fine k

end Holonomy

end

end OAI.Geometry.ExoticSphere
