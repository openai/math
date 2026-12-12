import OAI.CategoryTheory.BigradedDG.Morita.Localization
import OAI.Geometry.ExoticSphere.CableEvaluation
import OAI.Geometry.ExoticSphere.Pages.CablePairing

/-!
The cable overlap includes the page boundary and the free collars into the larger binding.
-/

open scoped OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Pages.Overlap
open Excision.ChamberOverlap OAI.CategoryTheory.BigradedDG.Morita.Pointed
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

section
variable {X Y : PointedCategory} {A : CategoryTheory.BigradedDG.Morita.DGAlgebra}

structure BasedPlacement (m : PointedFunctor X Y) (f : PointedFunctor (alg A) Y) where
  pageMap : X.category ⥤ₕ Y.category
  preserves_vacuum : pageMap.obj X.basepoint = Y.basepoint
  slotMap : CategoryTheory.BigradedDG.Morita.QuasiFunctor A Y.A (fun _ => pageMap.obj X.basepoint)
  page_eq : PointedFunctor.of _ _ pageMap.underlying preserves_vacuum = m
  slot_eq : PointedFunctor.of (alg A) Y slotMap preserves_vacuum = f

def basedPlacement (m : PointedFunctor X Y) (f : PointedFunctor (alg A) Y) :
    BasedPlacement m f := Classical.choice (by
  obtain ⟨a, F, e, h⟩ := m.exists_present
  obtain ⟨U, u⟩ := f.present (fun _ => a X.basepoint) e
    (fun | () => e.symm ▸ f.represents_basepoint)
  exact ⟨⟨⟨_, F⟩, e, U, h, u⟩⟩)

private lemma tensor_class_eq (F : X.category ⥤ₕ Y.category) (e : F.obj X.basepoint = Y.basepoint)
    (U : CategoryTheory.BigradedDG.Morita.QuasiFunctor A Y.A (fun _ => F.obj X.basepoint))
    (r : CategoryTheory.BigradedDG.Morita.RightAdjoint F.underlying) :
    ((U.pointedAt ()).comp (r.atPt X.basepoint)).kernelClass =
      (PointedFunctor.of (alg A) Y U e).kernel ≫ᶜ
        (PointedFunctor.of X Y F.underlying e).rightAdjoint := by
  obtain ⟨a, F⟩ := F
  change a X.basepoint = Y.basepoint at e
  induction e using inductionOnBasepoint
  erw [KernelClass.comp_eq, ← PointedFunctor.rightAdjoint_pointedFunctor]
  rfl

lemma left_class_eq (v : PointedFunctor (alg A) Y)
    (F : CategoryTheory.BigradedDG.Morita.AlgebraMorphism A Y.basepointEnd)
    (e : F.algebraClass = v.onBasepointEnd) :
    F.pointedBimodule.left.kernelClass = v.kernel ≫ᶜ Y.basepointEvaluation := by
  rw [CategoryTheory.BigradedDG.Morita.QuasiFunctor.kernelClass_left, ← OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.asPointedFunctor_ofMorphism,
      e,
      ← PointedFunctor.rightAdjoint_basepointEvaluation Y.basepointInclusion]
  conv => rhs; lhs; rw [← v.onBasepointEnd_basepointInclusion_from_alg]
  rw [PointedFunctor.kernel_compose, KernelClass.assoc,
      ← KernelClass.assoc Y.basepointInclusion.kernel,
      Y.fullyFaithful_basepointInclusion.kernel_rightAdjoint, KernelClass.unit_compose]

end

open Skein.EnhancedSewing Decomposition CableEvaluation Pages AnnularWords Charge.Collar

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories} {a : Page H R}
  {b : a.CornerData}
    {M : Models} {r : HeightSplitting} {P : SeamDecomposition r}
    {V : Manifold.Collars.CollaredPiece 2} (i : Manifold.Collars.OrientedEmbedding V.inside
        (negativePortPiece P 7).inside)
    (m : PointedFunctor (atObject b.corner a.vacuumPair) (pointedCategory R .lifted V))
    (f : PointedFunctor (alg (TwoSlotAlgebra M R)) (pointedCategory R .lifted V))

def ofPlacements : CableEmbedding b M P where
  domain := V
  inclusion := i
  embeddingFunctor := (basedPlacement m f).pageMap
  map_vacuum := (basedPlacement m f).preserves_vacuum
  rightAdjoint := (basedPlacement m f).pageMap.underlying.rightAdjointData
  free := (basedPlacement m f).slotMap

private lemma overlap_class_eq (p : CableEmbedding b M P) :
    p.exteriorModule.kernelClass =
      (PointedFunctor.of (alg (TwoSlotAlgebra M R)) (pointedCategory R .lifted p.domain) p.free
          p.map_vacuum).kernel ≫ᶜ
        (PointedFunctor.of (atObject b.corner a.vacuumPair) (pointedCategory R .lifted p.domain)
            p.embeddingFunctor.underlying p.map_vacuum).rightAdjoint :=
  tensor_class_eq (X := atObject b.corner a.vacuumPair) (Y := pointedCategory R .lifted p.domain)
    p.embeddingFunctor p.map_vacuum p.free p.rightAdjoint

lemma out_ofPlacements :
    (ofPlacements i m f).exteriorModule.kernelClass = f.kernel ≫ᶜ m.rightAdjoint := by
  rw [overlap_class_eq]
  exact congrArg₂ (fun x y => PointedFunctor.kernel x ≫ᶜ y.rightAdjoint)
    (basedPlacement m f).slot_eq (basedPlacement m f).page_eq

lemma fill_ofPlacements :
    (ofPlacements i m f).fill.algebraClass =
      (f ≫ᵥ pushforward R .lifted V (negativePortPiece P 7) i).onBasepointEnd := by
  rw [PointedFunctor.onBasepointEnd_compose, pushforward_onBasepointEnd]
  have e :=
    PointedFunctor.onBasepointEnd_of (X := alg (TwoSlotAlgebra M R)) (basedPlacement m f).slotMap
      (basedPlacement m f).preserves_vacuum
  rw [(basedPlacement m f).slot_eq] at e
  rw [e]
  exact OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_comp ..

end Pages.Overlap

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Pages.Overlap
open OAI.CategoryTheory.BigradedDG.Morita.Pointed Excision.ChamberOverlap PageEstimates
  Skein.VacuumPlacement
open Skein.EnhancedSewing Decomposition Manifold.Collars.InteriorCuts AnnularWords Charge.Collar
  CableEvaluation
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

section
variable {X Y U W M B T : PointedCategory}

private lemma base_change {A : CategoryTheory.BigradedDG.Morita.DGAlgebra}
    {a : PointedFunctor X Y} {c : PointedFunctor Y W} {i : PointedFunctor Y U}
    {j : PointedFunctor U M} {k : PointedFunctor W M} (bc : RestrictedComparison a c i j k)
    (base : PointedFunctor B Y) (p : PointedFunctor T B) (f : PointedFunctor T X)
    (ff : base.FullyFaithful) (es : p.EssentiallySurjective) (gen : f.Generates)
    (cone : p ≫ᵥ base = f ≫ᵥ a)
    (w : PointedFunctor (alg A) W)
    (r : PointedFunctor B W) (rt : r = base ≫ᵥ c)
    (out : KernelClass (alg A) B) (diag : KernelClass B atObjectUnit)
      (pay : KernelClass (alg A) atObjectUnit)
    (h : out = w.kernel ≫ᶜ r.rightAdjoint)
    (d : diag = base.kernel ≫ᶜ i.kernel ≫ᶜ U.basepointEvaluation)
    (e : pay = (w ≫ᵥ k).kernel ≫ᶜ M.basepointEvaluation) :
    out ≫ᶜ diag = pay := by
  rw [h, d, e, rt,
      ← KernelClass.assoc base.kernel, ← PointedFunctor.kernel_compose, ← KernelClass.assoc, KernelClass.assoc
        w.kernel (base ≫ᵥ c).rightAdjoint, bc base p f ff es gen cone A w,
      KernelClass.assoc, KernelClass.assoc, PointedFunctor.rightAdjoint_basepointEvaluation, PointedFunctor.kernel_compose, KernelClass.assoc]

end

abbrev cableTori (_ : Fin 2) : Manifold.Collars.CollaredPiece 2 := models.torus.cylinder

def slots (V : Manifold.Collars.CollaredPiece 2)
    (p : Manifold.Collars.OrientedEmbedding twoTorusBands V.inside) :
    Placement (.ofFamily cableTori) (.one V) where
  component i := ⟨(), (torusBandInclusion i).comp p⟩
  inj := by
    rintro ⟨i, x⟩ ⟨j, y⟩ e
    have h := sigma_mk_injective e
    have k := p.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj k
    rfl

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {r : HeightSplitting} {P : SeamDecomposition r}

abbrev CableEmbedding (P : SeamDecomposition r) :=
  CylinderGluing pantsEnds.splitCylinder (negativePortPiece P 7).inside

variable (C : AlgebraAction R .lifted)

def slotAction (V : Manifold.Collars.CollaredPiece 2)
    (p : Manifold.Collars.OrientedEmbedding twoTorusBands V.inside) :
    CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass (TwoSlotAlgebra models R)
      (chamberCategory R V).basepointEnd :=
  C.mapAlgebra (.ofFamily R .lifted cableTori) (.one R .lifted V) (slots V p)

lemma slotAction_post (V Z : Manifold.Collars.CollaredPiece 2)
    (p : Manifold.Collars.OrientedEmbedding twoTorusBands V.inside)
    (j : Manifold.Collars.OrientedEmbedding V.inside Z.inside) :
    slotAction C V p ≫ₜ (pushforward R .lifted V Z j).onBasepointEnd =
      slotAction C Z (p.comp j) := by
  unfold slotAction
  erw [pushforward_onBasepointEnd, ← C.one, ← C.seq]
  rfl

variable {L : PageResolution.PageSummands H R 2} {b : L.page.CornerData}
    (s : RearComparison pantsEnds.splitCylinder (diagonalSplitting b))

def pageAction (t : Overlap.CableEmbedding P) :
    PointedFunctor (pairedCategory (diagonalSplitting b)) (chamberCategory R t.V.withoutBoundary) :=
  s.comparison.base ≫ᵥ pushforward R .lifted pantsEnds.splitCylinder.R.withoutBoundary
    t.V.withoutBoundary t.rv

variable {t : Overlap.CableEmbedding P} (u : BoundaryAttachment t)

def outerAction :
    PointedFunctor (alg (TwoSlotAlgebra models R)) (chamberCategory R t.W.withoutBoundary) :=
  (slotAction C t.W.withoutBoundary u.torusEmbedding).asPointedFunctor ≫ᵥ
    (chamberCategory _ _).basepointInclusion

def innerAction :
    PointedFunctor (alg (TwoSlotAlgebra models R)) (chamberCategory R t.V.withoutBoundary) :=
  outerAction C u ≫ᵥ pushforward R .lifted t.W.withoutBoundary t.V.withoutBoundary
    t.separatingCut.west

def overlap : CableEvaluation.CableEmbedding b models P :=
  ofPlacements (b := b) t.vm (pageAction s t) (innerAction C u)

lemma out_overlap :
    (overlap C s u).exteriorModule.kernelClass = (innerAction C u).kernel ≫ᶜ
      (pageAction s t).rightAdjoint :=
  out_ofPlacements ..

abbrev fillInclusion (R : PhasedCategories) (t : Overlap.CableEmbedding P) :
    PointedFunctor (chamberCategory R t.V.withoutBoundary) (chamberCategory R (negativePortPiece P 7)) :=
  pushforward R .lifted t.V.withoutBoundary (negativePortPiece P 7) t.vm

lemma fill_corner :
    (overlap C s u).fill.algebraClass = (innerAction C u ≫ᵥ fillInclusion R t).onBasepointEnd :=
  fill_ofPlacements ..

lemma fill_slotAction :
    (overlap C s u).fill.algebraClass = slotAction C (negativePortPiece P 7) u.ambientEmbedding := by
  rw [fill_corner]
  unfold innerAction outerAction fillInclusion
  erw [PointedFunctor.onBasepointEnd_compose, PointedFunctor.onBasepointEnd_compose,
      PointedFunctor.onBasepointEnd_compose, PointedFunctor.onBasepointEnd_asPointedFunctor,
       PointedFunctor.onBasepointEnd_basepointInclusion_val,
       OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.comp_id, slotAction_post, slotAction_post]
  rfl

lemma filled_class_eq :
    (overlap C s u).eval.kernelClass =
      (innerAction C u ≫ᵥ fillInclusion R t).kernel ≫ᶜ (chamberCategory _ _).basepointEvaluation :=
  left_class_eq (innerAction C u ≫ᵥ fillInclusion R t) (overlap C s u).fill (fill_corner C s u)

variable (D : CategoryAction R .lifted)

def pagePair (t : Overlap.CableEmbedding P) :
    Skein.TangleCategory.SplitPlace (slab (PlanarCurves.page 2))
    (slab (PlanarCurves.page 2)) t.X := ⟨t.ax, t.bx, t.disj⟩

def pagePairAction (L : PageResolution.PageSummands H R 2) (t : Overlap.CableEmbedding P) :
    PointedFunctor ((ambientCategory L.page).tensor (ambientCategory L.page))
      (chamberCategory R t.X.withoutBoundary) :=
  binaryPushforward R .lifted L.page.surface.cylinder L.page.surface.cylinder t.X.withoutBoundary
    (pagePair t)

def pageEquiv (t : Overlap.CableEmbedding P) :
    PointedFunctor ((sourceOpp L.page).tensor (sourceCategory L.page))
      (chamberCategory R t.X.withoutBoundary) :=
  s.w.double ≫ᵥ pagePairAction L t

include D

lemma morita_pagePair (t : Overlap.CableEmbedding P) : (pageEquiv s t).IsMoritaEquivalence :=
  (s.w.double_morita L.base).compose (binaryPushforward_cover D L.page.surface.cylinder
      L.page.surface.cylinder
    t.X.withoutBoundary (pagePair t) t.cover).morita

lemma pairing_eq (t : Overlap.CableEmbedding P) :
    pairing (diagonalSplitting b) ≫ᵥ s.comparison.base =
      pageEquiv s t ≫ᵥ pushforward R .lifted t.X.withoutBoundary
        pantsEnds.splitCylinder.R.withoutBoundary t.xr := by
  rw [s.comparison.pair, pageEquiv, PointedFunctor.assoc]
  unfold pagePairAction bridgePair
  erw [← binaryPushforward_post D]
  have e : postpose (pagePair t) t.xr = tubes pantsEnds.splitCylinder :=
    pair_eq t.left_comm t.right_comm
  erw [e]

variable (w : OverlapLaws R .lifted)

include w

def fillingBaseChange :
    (overlap C s u).DiagonalComparison := by
  apply Classical.choice
  apply KernelClass.eq_iff.mp
  rw [KernelClass.comp_eq]
  exact base_change (i := bridgeInclusion L.page pantsEnds.splitCylinder) (k := fillInclusion R t)
    (a := pushforward R .lifted t.X.withoutBoundary pantsEnds.splitCylinder.R.withoutBoundary t.xr)
    (c := pushforward R .lifted pantsEnds.splitCylinder.R.withoutBoundary t.V.withoutBoundary t.rv)
    (j := pushforward R .lifted L.page.surface.cylinder (negativePortPiece P 7) t.um)
    (w.cylinderGluing_comparison (negativePortPiece P 7) t) s.comparison.base (pairing (diagonalSplitting b))
    (pageEquiv s t) s.comparison.ff (fun i => ⟨i, PointedFunctor.represents_pointedFunctor b.pair _ i⟩)
    (morita_pagePair s D t).generates (pairing_eq s D t) (innerAction C u)
    (pageAction s t) rfl _ _ _ (out_overlap C s u) s.comparison.diag (filled_class_eq C s u)

end Pages.Overlap

end

end OAI.Geometry.ExoticSphere
