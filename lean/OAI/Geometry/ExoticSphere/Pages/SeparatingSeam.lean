import OAI.Geometry.ExoticSphere.Pages.CuffPairing
import OAI.Geometry.ExoticSphere.Pages.Overlap
import OAI.Geometry.Skein.PerfectActionComparison

/-!
Cutting the cable sleeve along its separating seam identifies the distinguished class of the page
action.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Pages.Seam
open OAI.CategoryTheory.BigradedDG.Morita.Pointed Excision.ChamberOverlap PageEstimates
  Skein.VacuumPlacement

section
variable {X W L M : PointedCategory}

def westernFactor (f : PointedFunctor X W)
    (t : PointedFunctor L W)
    (S : Completion L) (marker : PointedFunctor M S.tgt) :
    KernelClass X M :=
  f.kernel ≫ᶜ t.rightAdjoint ≫ᶜ S.embed.kernel ≫ᶜ marker.rightAdjoint

variable {Y B V T : PointedCategory}

private lemma factorization
    (f : PointedFunctor X W) (w : PointedFunctor W V)
    (q : PointedFunctor Y T) (e : PointedFunctor T V)
    (m : PointedFunctor B V) (p : PointedFunctor Y B)
    (cone : p ≫ᵥ m = q ≫ᵥ e)
    (t : PointedFunctor L W) (s : PointedFunctor L T)
    (bc : t.rightAdjoint ≫ᶜ s.kernel = w.kernel ≫ᶜ e.rightAdjoint)
    (S : Completion L) (R : Completion T)
    (i : PointedFunctor M S.tgt) (hi : i.IsMoritaEquivalence)
    (out : KernelClass X B) (along : KernelClass B Y)
    (due : out = (f ≫ᵥ w).kernel ≫ᶜ m.rightAdjoint)
    (back : along = p.rightAdjoint) :
    out ≫ᶜ along = westernFactor f t S i ≫ᶜ
      (PointedFunctor.composeWithAdjoint (i ≫ᵥ S.map R s) (q ≫ᵥ R.embed)).kernelClass := by
  rw [westernFactor, PointedFunctor.kernelClass_composeWithAdjoint, PointedFunctor.kernel_compose,
      PointedFunctor.rightAdjoint_compose]
  simp only [KernelClass.assoc]
  rw [← KernelClass.assoc i.rightAdjoint, hi.rightAdjoint_kernel, KernelClass.unit_compose,
      ← KernelClass.assoc S.embed.kernel, ← PointedFunctor.kernel_compose, S.embed_map, PointedFunctor.kernel_compose,
      KernelClass.assoc, ← KernelClass.assoc R.embed.kernel, R.morita.kernel_rightAdjoint, KernelClass.unit_compose,
      ← KernelClass.assoc t.rightAdjoint, bc]
  rw [due, back, KernelClass.assoc, ← PointedFunctor.rightAdjoint_compose, cone,
      PointedFunctor.rightAdjoint_compose,
      PointedFunctor.kernel_compose, KernelClass.assoc, KernelClass.assoc]

end

open Skein.EnhancedSewing Decomposition Manifold.Collars.InteriorCuts AnnularWords Charge.Collar
  CableEvaluation Pages

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}

abbrev panelCategory (R : PhasedCategories) := chamberCategory R threeAnnuli.cylinder

abbrev panelHull (H : CategoryTheory.BigradedDG.Morita.PerfectHulls) (R : PhasedCategories) :=
  Completion.hull (panelCategory R) (H.hull _)

variable {r : HeightSplitting} {P : SeamDecomposition r}
    {L : PageResolution.PageSummands H R 2}

def panelToPage (L : PageResolution.PageSummands H R 2) :
    PointedFunctor (panelCategory R) (ambientCategory L.page) :=
  pushforward R .lifted threeAnnuli.cylinder L.page.surface.cylinder
    (CuffActions.cuffEmbedding pantsEnds)

abbrev simpleCorner (b : L.page.CornerData) (u : b.Label) := atObject (simpleCategory b) u

structure VacuumEquiv (b : L.page.CornerData) where
  label : b.Label
  vacuum : b.source.Isomorphic (b.simple label) b.unit
  equiv : PointedFunctor (simpleCorner b label) (panelHull H R).tgt
  morita : equiv.IsMoritaEquivalence
  sends (i : b.Label) :
    (equiv ≫ᵥ (panelHull H R).map (ambientCompletion L.page) (panelToPage L)).Represents i
      (b.functor.obj (b.simple i))

variable {b : L.page.CornerData} (s : RearComparison pantsEnds.splitCylinder (diagonalSplitting b))

abbrev pairedPages (L : PageResolution.PageSummands H R 2) :=
  (sourceOpp L.page).tensor (sourceCategory L.page)

def pairing (t : Overlap.CableEmbedding P) :
    PointedFunctor (pairedPages L) (ambientCategory L.page) :=
  s.w.double ≫ᵥ reversedStack R .lifted t.monodromy

def includeWest (R : PhasedCategories) (t : Overlap.CableEmbedding P) :
    PointedFunctor (panelCategory R) (chamberCategory R t.W.withoutBoundary) :=
  pushforward R .lifted threeAnnuli.cylinder t.W.withoutBoundary
    t.separatingCut.westBoundaryAttachment

def includePage (L : PageResolution.PageSummands H R 2) (t : Overlap.CableEmbedding P) :
    PointedFunctor (ambientCategory L.page) (chamberCategory R t.V.withoutBoundary) :=
  pushforward R .lifted L.page.surface.cylinder t.V.withoutBoundary t.separatingCut.east

def includeAcrossSeam (R : PhasedCategories) (t : Overlap.CableEmbedding P) :
    PointedFunctor (chamberCategory R t.W.withoutBoundary)
      (chamberCategory R t.V.withoutBoundary) :=
  pushforward R .lifted t.W.withoutBoundary t.V.withoutBoundary t.separatingCut.west

lemma seam_placement (t : Overlap.CableEmbedding P) :
    flanking t.separatingCut t.separatingCut.westBoundaryAttachment
      (CuffActions.cuffEmbedding pantsEnds) := by
  constructor
  · exact fun y w => ⟨_, rfl, rfl⟩
  · rw [t.openCollar]
    exact fun y w => ⟨_, rfl, rfl⟩

lemma seam_square (h : FlankingBC R .lifted) (L : PageResolution.PageSummands H R 2)
    (t : Overlap.CableEmbedding P) :
    (includeWest R t).rightAdjoint ≫ᶜ (panelToPage L).kernel =
      (includeAcrossSeam R t).kernel ≫ᶜ (includePage L t).rightAdjoint :=
  h threeAnnuli t.V.withoutBoundary t.W.withoutBoundary L.page.surface.cylinder t.separatingCut _ _
    (seam_placement t)

section

private lemma paired_inset (D : CategoryAction R .lifted)
    {Y : Manifold.Collars.OrientedManifold 2} {a : Page H R} {c : OpenCollar Y.toOpenManifold
        (slab a.surface)}
    (g : SplitCylinder a.surface Y c) :
    bridgePair a g = binaryPushforward R .lifted a.surface.cylinder a.surface.cylinder
      g.R.withoutBoundary
      (prepose g.inset g.inset (tubes g)) := by
  have h :
      pushforward R .lifted a.surface.cylinder a.surface.cylinder g.inset = PointedFunctor.unit _ :=
    (pushforward_isotopic D _ _ g.isotopic).symm.trans (pushforward_id D _)
  rw [binaryPushforward_pre D _ _ _ a.surface.cylinder a.surface.cylinder, h,
      ← PointedFunctor.unit_tensor, PointedFunctor.unit_compose]
  rfl

private lemma composite_inset (L : PageResolution.PageSummands H R 2)
    (D : CategoryAction R .lifted) (t : Overlap.CableEmbedding P) :
    bridgePair L.page pantsEnds.splitCylinder ≫ᵥ
      pushforward R .lifted pantsEnds.splitCylinder.R.withoutBoundary t.V.withoutBoundary t.rv =
    reversedStack R .lifted t.monodromy ≫ᵥ includePage L t := by
  have h :
      binaryPushforward R .lifted L.page.surface.cylinder L.page.surface.cylinder L.page.surface.cylinder
        (postpose (Overlap.pagePair t) t.xz) = reversedStack R .lifted t.monodromy :=
    thirds_reversedStack D _ _ t.thirds
  erw [paired_inset D, includePage, ← h, ← binaryPushforward_post D, ← binaryPushforward_post D]
  exact congrArg _ (pair_eq t.leftInset_comm t.rightInset_comm)

lemma page_square (D : CategoryAction R .lifted) (t : Overlap.CableEmbedding P) :
    PageEstimates.pairing (diagonalSplitting b) ≫ᵥ Overlap.pageAction s t =
      Seam.pairing s t ≫ᵥ includePage L t := by
  rw [Overlap.pageAction, ← PointedFunctor.assoc, s.comparison.pair]
  erw [PointedFunctor.assoc, composite_inset L D, Seam.pairing, PointedFunctor.assoc s.w.double]

end

lemma exists_page_labels {r₀ : CylinderOps} (h : PageResolution.GeometricStacking R r₀ 2)
    (t : Overlap.CableEmbedding P) (x : pairedPages L) :
    ∃ i j, (Seam.pairing s t ≫ᵥ (ambientCompletion L.page).embed).Represents x
      (L.page.stack r₀ i j) := by
  obtain ⟨a, i⟩ := x
  obtain ⟨j, _, e⟩ := h.place t.monodromy t.deckSurjective a

  have tags : s.w.double.Represents (a, i) (L.page.tangle a, L.page.tangle i) :=
    PointedFunctor.represents_tensor (s.w.sends a) (toAmbient_sends L.page i)
  have tr :
      (slabMap R .lifted t.monodromy).Represents (L.page.tangle a) (L.page.tangle j) :=
    (pushforward_sends R .lifted L.page.surface.cylinder L.page.surface.cylinder
      t.monodromy.onCylinder (L.page.tangle a)).change_right e
  have stack := PointedFunctor.represents_compose (PointedFunctor.represents_tensor
      (PointedFunctor.represents_unit (ambientCategory L.page) (L.page.tangle i)) tr)
    (stack_sends R r₀ .lifted L.page.surface (L.page.tangle i) (L.page.tangle j))
  have loop := PointedFunctor.represents_compose
    (sends_cross (ambientCategory L.page) (ambientCategory L.page) (L.page.tangle a) (L.page.tangle i)) stack
  exact ⟨i, j, PointedFunctor.represents_compose (PointedFunctor.represents_compose tags loop)
    (PointedFunctor.represents_pointedFunctor L.page.hull.inclusion (emptyTangle) _)⟩

private lemma vacuum_ne_zero (a : Page H R) (d : a.GeneratorLaws)
    (l : a.category.PositiveGenerators a.simple) : a.category.one
      (ambientCompletion a).tgt.basepoint ≠ 0 := by
  have v : a.category.Isomorphic (a.simple a.empty) (a.hull.includeObj emptyTangle) := by
    rw [← a.empty_eq_vacuum]
    exact d.vacuum
  intro e
  have k := v.some.inverse_laws.2
  change a.category.underlying.one (a.hull.includeObj emptyTangle) = 0 at e
  apply l.nonzero a.empty
  change a.category.underlying.one _ = 0
  rw [← k, ← CategoryTheory.BigradedDG.Morita.id_cohomComp v.some.val, e]
  simp

variable {t : Overlap.CableEmbedding P} (g : VacuumEquiv b)
    (C : AlgebraAction R .lifted) (u : BoundaryAttachment t)

def westernModule :
    KernelClass (alg (TwoSlotAlgebra models R)) (simpleCorner b g.label) :=
  westernFactor (Overlap.outerAction C u) (includeWest R t) (panelHull H R) g.equiv

def pageModule (t : Overlap.CableEmbedding P) :
    CategoryTheory.BigradedDG.Morita.PointedBimodule (simpleCategory b) L.page.envelopingCategory
      g.label L.page.vacuumPair :=
  PointedFunctor.composeWithAdjoint
    (g.equiv ≫ᵥ (panelHull H R).map (ambientCompletion L.page) (panelToPage L))
    (Seam.pairing s t ≫ᵥ (ambientCompletion L.page).embed)

lemma page_hom_bounds {r₀ : CylinderOps} (h : PageResolution.GeometricStacking R r₀ 2)
    (t : Overlap.CableEmbedding P) (i x) :
    ∃ d e, ∃ m :
      CategoryTheory.BigradedDG.Morita.CohomologyMap ((pageModule s g t).bimodule.c i x)
        (L.page.category.homComplex (L.page.stack r₀ d e) (b.functor.obj (b.simple i))),
        Function.Bijective m :=
  let ⟨d, e, k⟩ := exists_page_labels s h t x
  ⟨d, e, PointedFunctor.read_composeWithAdjoint (g.sends i) k⟩

lemma page_point_ne_zero (l : L.page.category.PositiveGenerators L.page.simple)
    (t : Overlap.CableEmbedding P) :
    (pageModule s g t).point ≠ 0 :=
  PointedFunctor.composeWithAdjoint_ne _ _ (vacuum_ne_zero _ L.base l)

lemma westernModule_eq : (westernModule g C u).rep.kernelClass = westernModule g C u :=
  KernelClass.rep_eq _

lemma overlap_factors (D : CategoryAction R .lifted) (w : FlankingBC R .lifted)
    (along : CategoryTheory.BigradedDG.Morita.RightAdjoint b.pair) :
    Nonempty (CategoryTheory.BigradedDG.Morita.PointedEquivalence
        ((Overlap.overlap C s u).exteriorModule.comp (along.atPt L.page.vacuumPair))
      ((westernModule g C u).rep.comp (pageModule s g t))) := by
  apply KernelClass.eq_iff.mp
  rw [KernelClass.comp_eq, KernelClass.comp_eq, westernModule_eq]
  exact factorization (Overlap.outerAction C u) (includeAcrossSeam R t)
    (Seam.pairing s t) (includePage L t) (Overlap.pageAction s t) (PageEstimates.pairing (diagonalSplitting b)) (page_square s D t)
    (includeWest R t) (panelToPage L) (seam_square w L t) (panelHull H R) (ambientCompletion L.page) g.equiv g.morita
    _ _ (Overlap.out_overlap C s u) (PointedFunctor.rightAdjoint_pointedFunctor along L.page.vacuumPair).symm

def seamFactorization {r₀ : CylinderOps} (h : PageResolution.GeometricStacking R r₀ 2)
    (D : CategoryAction R .lifted) (w : FlankingBC R .lifted)
    (l : L.page.category.PositiveGenerators L.page.simple) :
    EvaluationFactorization (Overlap.overlap C s u) r₀ where
  unitIndex := g.label
  unit := g.vacuum
  unitModule := (westernModule g C u).rep
  body := pageModule s g t
  stack := page_hom_bounds s g h t
  body_nonzero := page_point_ne_zero s g l t
  along := b.pair.rightAdjointData
  transparent i N := b.pair.rightAdjointData.enter_bij N () i
  exterior_eq := overlap_factors s g C u D w _

end Pages.Seam

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages.Seam
open OAI.CategoryTheory.BigradedDG.Morita.Pointed Excision.ChamberOverlap PageEstimates
  Skein.EnhancedSewing Decomposition Manifold.Collars.InteriorCuts AnnularWords CuffActions

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {F : Skein.TangleOperad.PerfectAction H R} {P : F.action.OperadLaws}
    (L : PageResolution.PageSummands H R 2)

lemma sends_on_inclusion (c : F.Comparison P) (x : cuffCategory H R .lifted) :
    ((panelHull H R).map (ambientCompletion L.page) (panelToPage L)).Represents x
      ((phasedInsertion pantsEnds F P).obj x) := by
  let o :=
    R.emptyBoundaryOps.one .lifted cuffCylinder L.page.surface.cylinder (cuffEmbedding pantsEnds)
  have eq : phasedInsertion pantsEnds F P = P.inducedFunctorOne o := by
    unfold phasedInsertion cuffInsertion
    rw [Annulus.BandDuality.DisjointPlacements.single_op R.emptyBoundaryOps]
    rfl
  rw [eq]
  exact Completion.represents_of_extension (X := panelCategory R) (Y := ambientCategory L.page)
    _ _ (R.one o) (R.emptyBoundaryOps.unary_empty ..) (P.inducedFunctorOne o) (c.unaryAlongHull o) x

variable {L}
    {rail : CylinderOps} {k : AnnularModelAt R rail models .lifted}
    (g : CuffSimples pantsEnds F P k L) (d : DiagonalSplitting L.page)
    (c : F.Comparison P)

include c

def vacuumEquiv : VacuumEquiv (Cuffs.binding g d) where
  label := nilTripleWeight .lifted
  vacuum := g.unit
  equiv := ((panelHull H R).tgt.fitsFullSubcategory (cuffSimple F k) (nilTripleWeight .lifted) g.lines.generates g.unit).1
  morita := ((panelHull H R).tgt.fitsFullSubcategory _ _ g.lines.generates g.unit).2.1
  sends i := PointedFunctor.represents_compose
    (((panelHull H R).tgt.fitsFullSubcategory _ _ g.lines.generates g.unit).2.2 i)
    (sends_on_inclusion L c _)

lemma vacuumEquiv_sends (i) : (vacuumEquiv g d c).equiv.Represents i (cuffSimple F k i) :=
  ((panelHull H R).tgt.fitsFullSubcategory _ _ g.lines.generates g.unit).2.2 i

end Pages.Seam

end

end OAI.Geometry.ExoticSphere
