import OAI.CategoryTheory.DG.BarGluing.ConstantVertex
import OAI.Geometry.ExoticSphere.Holonomy.ComparingCuts
import OAI.Geometry.ExoticSphere.Holonomy.DiskMoritaCriterion
import OAI.Geometry.ExoticSphere.Holonomy.HeightResolution
import OAI.Geometry.Skein.Collar.EquivariantComparison
import OAI.Geometry.Skein.SeamGrammar.Excision

/-!
Excision along a seam together with the height resolution establishes the disk Morita criterion for
decomposable surfaces.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Holonomy

open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Skein.SeamGrammar Skein.EnhancedSewing Set Function

namespace SeamCut

private lemma strips :
    ∃ s : ℕ → CollarProfile, Pairwise (fun i j => Disjoint (range (s i).bandMap)
        (range (s j).bandMap)) := by
  choose g hg using fun x : Band => exists_gt x
  let a : ℕ → Band := Nat.rec 0 (fun _ => g)
  have m : StrictMono a := strictMono_nat_of_lt_succ (fun _ => hg _)
  choose s l r using fun i => CollarProfile.exists_affineAtEnd
    (a i).2.1.le (show (a i).val < (a (i+1)).val from m (Nat.lt_succ_self _))
    (a (i+1)).2.2.le zero_lt_one zero_lt_one
  refine ⟨s, ?_⟩
  suffices ∀ i j : ℕ, i < j → Disjoint (range (s i).bandMap) (range (s j).bandMap) from
    fun _ _ h => (lt_or_gt_of_ne h).elim (this _ _) (fun g => (this _ _ g).symm)
  intro i j e
  have p : (s i).Before (s j) := by
    change (s i) (endpoint true) ≤ (s j) (endpoint false)
    rw [(r _).endpoint_eq, (l _).endpoint_eq]
    exact Subtype.coe_le_coe.mpr (m.monotone (show i+1 ≤ j from e))
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, k⟩
  exact (p.lt x y).ne k.symm

private def stripFamily (n : ℕ) : Manifold.Collars.OrientedEmbedding Annulus Annulus :=
  let t := strips.choose n
  { f := Prod.map id t.bandMap
    preservesOrientation := (Manifold.Orientation.PreservesOrientation.identity
        Manifold.Orientation.circleOrientation).prod t.bandMap_pos
    inj := injective_id.prodMap t.bandMap_strict.injective }

private def windows (n : ℕ) : TopologicalSpace.Opens Annulus.X :=
  ⟨⋃ i : Fin n, range (stripFamily i).f, isOpen_iUnion fun _ => (stripFamily
        _).embedding.isOpen_range⟩

abbrev annularWindow (n : ℕ) := Annulus.part (windows n)

private def annulusPlacement {n : ℕ} (i : Fin n) :
    Manifold.Collars.OrientedEmbedding Annulus (annularWindow n) where
  f x := ⟨(stripFamily i).f x, mem_iUnion.mpr ⟨i, x, rfl⟩⟩
  preservesOrientation := (Annulus.partPlace (windows n)).preservesOrientation.of_comp_left
    Subtype.val_injective (stripFamily i).preservesOrientation
  inj _ _ e := (stripFamily i).inj (congrArg Subtype.val e)

private def stacked (n : ℕ) : (Fin n × Annulus.X) ≃ (annularWindow n).X :=
  Equiv.ofBijective (fun p => (annulusPlacement p.1).f p.2) (by
    constructor
    · rintro ⟨i, x⟩ ⟨j, y⟩ e
      have h : i = j := by
        by_contra g
        apply Set.disjoint_left.mp (strips.choose_spec (Fin.val_injective.ne g))
          (mem_range_self x.2)
        exact ⟨y.2, congrArg (fun z : (annularWindow n).X => z.val.2) e.symm⟩
      subst j
      cases (annulusPlacement i).inj e
      rfl
    · intro z
      obtain ⟨i, y, k⟩ := mem_iUnion.mp z.2
      exact ⟨⟨i, y⟩, Subtype.ext k⟩)

private lemma covered {n : ℕ} (y : (annularWindow n).X) :
    ∃ i z, (annulusPlacement i).f z = y :=
  let ⟨⟨i, z⟩, e⟩ := (stacked n).surjective y
  ⟨i, z, e⟩

variable {S : Manifold.Collars.OrientedManifold 2} (b : HeightDecomposition S)

private def bandFn (p : (annularWindow b.n).X × Band) : (total S).X :=
  let z := (stacked b.n).symm p.1
  (z.2.1, (b.middle z.1).f (z.2.2, p.2))

private lemma point (i) (x : Annulus.X) (t) :
    bandFn b ((annulusPlacement i).f x, t) = (x.1, (b.middle i).f (x.2, t)) :=
  congrArg (fun z : Fin b.n × Annulus.X => (z.2.1, (b.middle z.1).f (z.2.2, t)))
    ((stacked b.n).symm_apply_apply (i, x))

private lemma piece (i) :
    Manifold.Orientation.PreservesOrientation Annulus.cylinder.inside.orientation
      (total S).orientation
      (bandFn b ∘ (annulusPlacement i).onCylinder.f) := by
  rw [show bandFn b ∘ (annulusPlacement i).onCylinder.f =
        Prod.map id (b.middle i).f ∘ Equiv.prodAssoc _ _ _
      from funext fun ⟨x, t⟩ => point b i x t, Manifold.Collars.cylinder_orientation]
  exact (Manifold.Orientation.positive_assoc Manifold.Orientation.circleOrientation
      Manifold.Orientation.bandOrientation Manifold.Orientation.bandOrientation).comp
    ((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod (b.middle i).preservesOrientation)

private def band : Manifold.Collars.OrientedEmbedding (annularWindow b.n).cylinder.inside (total S) where
  f := bandFn b
  preservesOrientation := Manifold.Orientation.positive_of (by
    rintro ⟨y, t⟩
    obtain ⟨i, x, rfl⟩ := covered y
    exact ((annulusPlacement i).onCylinder.preservesOrientation.pointwise (x, t)).of_comp_right ((piece b i).pointwise (x, t)))
  inj := by
    rintro ⟨x, t⟩ ⟨y, u⟩
    obtain ⟨i, ⟨x, p⟩, rfl⟩ := covered x
    obtain ⟨j, ⟨y, q⟩, rfl⟩ := covered y
    rw [point, point]
    intro e
    have k : (b.middle i).f (p, t) = (b.middle j).f (q, u) := congrArg Prod.snd e
    have : i = j := by
      by_contra h
      exact Set.disjoint_left.mp (b.disjoint h) (mem_range_self (p, t)) ⟨_, k.symm⟩
    subst j
    have : x = y := congrArg Prod.fst e
    subst y
    cases (b.middle i).inj k
    rfl

private lemma level (x : (total S).X) (t : Band) :
    (∃ y, (band b).f (y, t) = x) ↔ b.height x.2 = t.val := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨i, z, rfl⟩ := covered y
    rw [show (band b).f = bandFn b from rfl, point]
    exact b.level ..

  · intro e
    have : x.2 ∈ ⋃ i, range (b.middle i).f := by
      rw [b.middle_range]
      exact ⟨e.symm ▸ t.2.1, e.symm ▸ t.2.2⟩
    obtain ⟨i, ⟨y, w⟩, k⟩ := mem_iUnion.mp this
    have : w = t := Subtype.ext (by rw [← b.level i y w, k, e])
    subst w
    exact ⟨_, (point b i (x.1, y) t).trans (Prod.ext rfl k)⟩

private lemma proper (d : Half) :
    IsClosed ((band b).f '' {a | |a.2.val| ≤ d.val}) := by
  rw [show (band b).f '' {a | |a.2.val| ≤ d.val} =
      {x | |b.height x.2| ≤ d.val} from ?_]
  · exact isClosed_le (b.continuous.comp continuous_snd).abs continuous_const
  ext x
  constructor
  · rintro ⟨⟨y, t⟩, h, e⟩
    change |b.height x.2| ≤ d.val
    rw [(level b x t).mp ⟨y, e⟩]
    exact h
  · intro h
    let t : Band := ⟨b.height x.2, abs_lt.mp (lt_of_le_of_lt h d.2.2)⟩
    obtain ⟨y, e⟩ := (level b x t).mpr rfl
    exact ⟨(y, t), h, e⟩

def seam (h : PhaseMode) : Seam (nil h (total S).withoutBoundary) (annularWindow b.n) where
  band := band b
  proper := proper b
  away := Set.disjoint_right.mpr (by
    rintro _ ⟨⟨x, _⟩, _⟩
    exact isEmptyElim (show (OpenManifold.empty 2).X from x))

lemma mem_narrowBand_slice_iff (h : PhaseMode) (x : (total S).X) (t : Band) :
    (∃ y, (seam b h).narrowBand (y, t) = x) ↔
      b.height x.2 = (contractProfile.bandMap t).val :=
  level b x (contractProfile.bandMap t)

end SeamCut
end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category Functor OAI.CategoryTheory.DG.DGCat

open Skein.CollaredCut

private lemma along
    {I J : Type} [SmallCategory I] [SmallCategory J]
    {K : Type*} [Category* K] [HasProjections K]
    (u : I ⥤ J) (C : Skein.SeamGrammar.HeightDiagram.DiagramCone J (ActiveCat K))
    {F G : SplitDiagram K DGCat} (t : F ⟶ G) (w : ∀ i, DKEquivalence (t.app i)) :
    FullyFaithfulHocolim (whiskerLeft u (C.map F.activeCat).naturality) ↔
      FullyFaithfulHocolim (whiskerLeft u (C.map G.activeCat).naturality) :=
  let f := (SplitDiagram.forget _ _).map t
  FullyFaithfulHocolim.transfer (whiskerLeft (u ⋙ C.base) f) (f.app C.color)
    (fun i => f.naturality (C.naturality.app (u.obj i)))
    (fun i => (w (C.base.obj (u.obj i)).underlying).morita)
    (w _).1

open Manifold.Gluing Manifold.Cutting
open Skein.EnhancedSewing Skein.Collar Skein.SeamGrammar Skein.SeamGrammar.HeightDiagram

variable [BarGluing.HasBarGluing] [Finality DGCat]
    {h : PhaseMode} {w : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2}
      {σ : Skein.EnhancedSewing.Seam w Y}
    {F : Skein.SpatialAlgebra.GlobalDiagram h} {E : SplitDiagram (TermContext (BoundaryColor h))
        DGCat}

theorem fullyFaithfulHocolim_movingClosure
    (S : ComparisonSpan F E) (r : SatisfiesExcision E)
    (s : σ.Split) (v : SurfacePoints h Y) :
    FullyFaithfulHocolim (whiskerLeft (CutScale.constant v)
      ((movingClosure s).vertexClose (Skein.SpatialAlgebra.labelledDiagram F).activeCat)) := by
  have step : FullyFaithfulHocolim (whiskerLeft (CutScale.constant v)
      (((grammarCone h Y).map s.cutLabeling.preservesSlots.toPreservesCuts.activeCat).map E.activeCat).naturality) :=
    BarGluing.fullyFaithfulComparison_scale (t := (s.cutDiagram E).joinCone trivial) v
      (BarGluing.HasBarGluing.prepend (r.segal.pull s.cutLabeling.preservesSlots.toPreservesCuts) (r.rigid s))
      (r.excises s)
  rw [← constantCone_erase s] at step
  change FullyFaithfulHocolim (whiskerLeft (CutScale.constant v)
    (((atVertex s).map (Skein.SpatialAlgebra.labelledDiagram F).activeCat).naturality))
  rw [← constantCone_map_project_constantFamily_unit s]
  exact (along (CutScale.constant v) (constantCone s) S.spatialComparison S.we_spatialComparison).mp
    ((along (CutScale.constant v) (constantCone s) S.classComparison S.we_classComparison).mpr step)

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category Functor OAI.CategoryTheory.DG.DGCat

open HeightCuts

private lemma map_cocone
    {C D : Type*} [Category* C] [Category* D]
    [HasCofFactorization C] [HasCofFactorization D] [Relative C] [Relative D] [CofCategory C]
      [CofCategory D]
    [Limits.HasColimitsOfSize.{0, 0} C] [Limits.HasColimitsOfSize.{0, 0} D]
    {F : C ⥤ D} [Limits.PreservesColimitsOfSize.{0, 0} F]
    (d : Homotopical F) (p : PreservesCof F)
    {I : Type} [SmallCategory I] {X : I ⥤ C} {A : C}
    {t : X ⟶ (const _).obj A}
    (h : IsHocolim (ho t)) :
    IsHocolim (ho (whiskerPoint t F)) := by
  have k := d.keeps_of_preserves p h
  rw [Homotopical.mapCocone, d.post_ho, ← ho_comp] at k
  have e : whiskerRight t F ≫ (constComp _ _ _).hom = whiskerPoint t F :=
    NatTrans.ext (funext fun i => comp_id (F.map (t.app i)))
  rwa [e] at k

attribute [local instance] relativeDK

private lemma isCocone_morita
    {I : Type} [SmallCategory I] {X : I ⥤ DGCat} {A : DGCat}
    {t : X ⟶ (const _).obj A}
    (h : IsHocolim (ho t)) :
    letI := relativeMorita
    IsHocolim (ho t) := by
  have d : @Homotopical DGCat _ relativeDK DGCat _ relativeMorita (𝟭 DGCat) :=
    fun _ _ _ g => DKEquivalence.morita g
  exact @map_cocone _ _ _ _ _ _ relativeDK relativeMorita _ _ _ _ _ _ d
    (fun _ _ _ f => f) _ _ _ _ _ h

variable [Finality DGCat] [HasPresheafModels DGCat] [Topology.PrismDescent.Descent]

theorem DiskMoritaCriterion.of_heightCuts {A : Atlas} {P : ActiveContexts A.withDisk ⥤ DGCat}
    (h : ∀ l, ∃ B : HeightCuts A l, FullyFaithfulHocolim (send P B.patchInclusion)) :
    DiskMoritaCriterion A P := by
  intro X Y f a wide w g l
  obtain ⟨B, b⟩ := h l
  have c : FullyFaithfulHocolim (send Y B.patchInclusion) :=
    (FullyFaithfulHocolim.transfer
      (whiskerLeft B.patchDiagram a) (a.app _)
      (fun r => a.naturality (B.patchInclusion.app r))
      (fun _ => w _) (w _).1).mp b
  exact (FullyFaithfulHocolim.ff_iff (s := send Y B.patchInclusion)
    (isCocone_morita (B.colimit_patchInclusion (extendsFromDisk wide)))
    (whiskerLeft B.patchDiagram f) (f.app _)
    (fun r => f.naturality (B.patchInclusion.app r))
    (fun r => g (B.diskSurfaceContexts r))).mpr c

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category Functor OAI.CategoryTheory.DG.DGCat

open Manifold.Gluing Manifold.Cutting
open Skein.EnhancedSewing Skein.SpatialAlgebra Skein.PhasedTangle Skein.SeamGrammar
  Skein.SeamGrammar.HeightDiagram Skein.Collar
open Skein.CollaredCut HeightCuts Set

variable {h : PhaseMode} {A : Atlas} {l : A.withDisk.Label}
    (b : HeightDecomposition (A.withDisk.productChart l).surface)

private def rescaledCuts : HeightCuts A l :=
  ⟨b, contractProfile.bandMap, contractProfile.bandMap_strict.injective⟩

private def heightCutModel :
    HeightCutModel (rescaledCuts b) (terminalCollar (SeamCut.seam b h)).cutCollar where
  place := .refl _
  onto := fun x => ⟨x, rfl⟩
  clear := decoratedTangle emptyTangle
  zero_input := rfl
  cuts r x := by
    constructor
    · rintro ⟨⟨y, t⟩, ⟨i, k⟩, e⟩
      change r.height i = t at k
      subst t
      exact ⟨i, (SeamCut.mem_narrowBand_slice_iff b h x _).mp ⟨y, e⟩⟩
    · rintro ⟨i, k⟩
      obtain ⟨y, e⟩ := (SeamCut.mem_narrowBand_slice_iff b h x (r.height i)).mpr k
      exact ⟨(y, _), ⟨i, rfl⟩, e⟩

variable [BarGluing.HasBarGluing]

theorem DiskMoritaCriterion.of_resolved
    (s : A.withDisk.Decomposable)
    {F : GlobalDiagram h} {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
    (S : ComparisonSpan F E)
    (c : CoverGeneratedLocal F)
    (r : SatisfiesExcision E) :
    DiskMoritaCriterion A (activeCylinderFunctor A h ⋙ (Skein.SpatialAlgebra.labelledDiagram F).activeCat) := by
  let := Topology.PrismDescent.descent
  apply DiskMoritaCriterion.of_heightCuts
  intro l
  let a := (s l).some
  let t := (SeamCut.seam a h).canonical
  exact ⟨rescaledCuts a,
    (heightCutModel a).fullyFaithfulHocolim (c.labelledDiagram S.isLocal) (movingClosure t) (fullyFaithfulHocolim_movingClosure S r t 0)⟩

theorem DiskMoritaCriterion.atlas_comparison
    (s : A.withDisk.Decomposable)
    {S : PhasePair} {R : S.Reflection}
    (M : EquivariantModel R)
    (c : S.Covered)
    (r : SatisfiesExcision (M.classDiagram h)) :
    DiskMoritaCriterion A (activeCylinderFunctor A h ⋙ (Skein.SpatialAlgebra.labelledDiagram (S.globalDiagram h)).activeCat) :=
  DiskMoritaCriterion.of_resolved s (M.comparisonSpan h) (c h) r

end Holonomy

end

end OAI.Geometry.ExoticSphere
