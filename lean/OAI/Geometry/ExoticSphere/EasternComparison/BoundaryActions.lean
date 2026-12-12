import OAI.Geometry.ExoticSphere.EasternComparison.MarkedEquivalences
import OAI.Geometry.ExoticSphere.EasternComparison.RestrictedGluing
import OAI.Geometry.Skein.SeamAction.Sewing

/-!
Realization of the comparison kernel from boundary and page actions. Gluing realizes the eastern
composite pairing.
-/

/-! ## Marked matches -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option genSizeOf false

namespace EasternComparison

open _root_.CategoryTheory hiding Arrow
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.GrassmannH
  OAI.CategoryTheory.BigradedDG.Morita.Pointed

section

variable {I : Type}

private lemma evaluation_kernelClass {D : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
    {i : I} {Z : DGCat} {k : Z.Obj}
    {P : CategoryTheory.BigradedDG.Morita.Bimodule D
        (CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory Z)}
      (o : ColumnModule.DerivedEquivalence P)
    {M : CategoryTheory.BigradedDG.Morita.LeftModule D} (x : PureMark (P.c i k))
    (y : PureMark ((o.model M).C k)) (z : PureMark (M.c i ()))
    (h : o.evalGenerator (M := M) x.val y.val = z.val) :
    kernelClass P x ≫ᶜ markedClass (o.model M) y = kernelClass M z := by
  rw [markedClass_col, ←kernelClass_join]
  exact kernelClass_eq (o.counitApp M).hom h

variable {V : Type} {A : AlgebraDiagram V DGCat} {v : V}

structure ComparisonTest (D : CategoryTheory.BigradedDG.Morita.IndexedCategory I) (i : I)
    (ε : V → ℤ) (X Y : PointedAction A v) where
  pairingData : KernelCorrespondence D ε X.moduleDiagram Y.moduleDiagram
  test : pairingData.FiberMark v i (Y.pairObj X)
  zero : ε v = 0

namespace ComparisonTest

variable {D : CategoryTheory.BigradedDG.Morita.IndexedCategory I} {i : I} {ε : V → ℤ}
  {X Y : PointedAction A v}
    (s : ComparisonTest D i ε X Y)

def pairing : MarkedPairing ε X Y where
  zero := s.zero
  target := s.pairingData.modelCat
  targetObj := s.test.modelObj
  algebraDiagram := s.pairingData.algebraDiagram
  algebraRep := s.pairingData.algebraRep
  moduleDiagram := s.pairingData.moduleDiagram
  sourceObj := s.test.diagramObj
  pairingData := s.pairingData.transposition
  solution := s.pairingData.solution
  splits := s.test.split
  joins := s.test.join

def comparisonKernel : KernelClass (atObject D i) s.pairing.targetPointed :=
  kernelClass s.pairingData.bimodule ⟨_, s.test.pure⟩

/-- `Corresponds` with both marks. -/
structure ModuleRealization (p : CategoryTheory.BigradedDG.Morita.PointedLeftModule D i) where
  kernel : MarkedKernel X Y
  realization : s.pairingData.Corresponds p.bimodule kernel.segalKernel
  evaluatesMark : realization.toModuleClass s.test kernel.mark.val = pure p.point

lemma exists_restrictDiagram (p : CategoryTheory.BigradedDG.Morita.PointedLeftModule D i) :
    Nonempty (s.ModuleRealization p) := by
  let a := s.pairingData.kernelIso p.bimodule
  obtain ⟨x, k⟩ :=
    (PureMark.shift_bij (a.alpha s.test) s.zero (a.alpha_bij _)).2 (PureMark.ofClass p.point_degree)
  exact ⟨⟨⟨_, x⟩, a, congrArg PureMark.val k⟩⟩

def realizeModule (p : CategoryTheory.BigradedDG.Morita.PointedLeftModule D i) :
    s.ModuleRealization p :=
  (s.exists_restrictDiagram p).some

variable {s} {p : CategoryTheory.BigradedDG.Morita.PointedLeftModule D i}

namespace ModuleRealization
variable (l : s.ModuleRealization p)

def toRepresentedKernel : RepresentedKernel s.pairing :=
  ⟨l.kernel, s.pairingData.equivalenceData.model p.bimodule, l.realization.iso⟩

lemma kernelClass_eq :
    p.kernelClass = s.comparisonKernel ≫ᶜ l.toRepresentedKernel.moduleClass := by
  symm
  refine Eq.trans (evaluation_kernelClass s.pairingData.equivalenceData
      ⟨_, s.test.pure⟩ l.toRepresentedKernel.moduleMark
    (PureMark.ofClass p.point_degree) ?_) (kernelClass_halo p.bimodule p.point_degree)
  exact (l.realization.toModuleClass_eq s.test l.kernel.mark.val).symm.trans l.evaluatesMark

end ModuleRealization

end ComparisonTest

end

/-! ## Mark calculation at the paste -/

open Decomposition Skein.EnhancedSewing Manifold.Gluing Manifold.Cutting
open OAI.Algebra.BigradedComplex

variable {h : PhaseMode} {b : OpenManifold 2} {H G Y : Manifold.Collars.OrientedManifold 3}
  {L M N : Manifold.Collars.OrientedBody b}
  {R : PhasedCategories} {B : GluingAdjoints R} {s : CutTriple H G Y L M N}
  (P : CategoryTheory.BigradedDG.Morita.PointedLeftModule (R.closedCategory h H) emptyTangle)
    (Q : CategoryTheory.BigradedDG.Morita.PointedLeftModule (R.closedCategory h G) emptyTangle)

/-- Paste mark read via the couple map. -/
structure GluedMark (J : SewnModule B s P.bimodule Q.bimodule) where
  mark : J.paste.cohomology emptyTangle ()
  grade : CategoryTheory.BigradedDG.Morita.Homogeneous 0 mark
  read : transportMark ⟨J.paste, mark, grade⟩ (B.gluing.glue_empty s.outside h) =
    J.pairing (p := 0) emptyTangle emptyTangle emptyTangle
      (transportMark P (B.gluing.glue_empty s.left h))
      (transportMark Q (B.gluing.glue_empty s.right h))

variable {P Q}

private lemma cast_heq {I : Type} {A : CategoryTheory.BigradedDG.Morita.IndexedCategory I} {i j : I}
    (U : CategoryTheory.BigradedDG.Morita.PointedLeftModule A i) (e : j = i)
      (x : U.bimodule.grassmannH j ()) :
    HEq x (GrassmannH.pure U.point) ↔ IsMonomial ∅ x (transportMark U e) := by
  subst j
  exact ⟨fun h => (eq_of_heq h).symm ▸ monomial_pure U.point_degree, fun h => heq_of_eq h.monomial⟩

namespace GluedMark
variable {J : SewnModule B s P.bimodule Q.bimodule} (v : GluedMark P Q J)

def composite :
    CategoryTheory.BigradedDG.Morita.PointedLeftModule (R.closedCategory h Y) emptyTangle :=
  ⟨J.paste, v.mark, v.grade⟩

open scoped symmDiff

lemma pairMark_heq
    (x : P.bimodule.grassmannH (B.gluing.join s.left 0 emptyTangle emptyTangle) ())
    (y : Q.bimodule.grassmannH (B.gluing.join s.right 0 emptyTangle emptyTangle) ())
    (hx : HEq x (GrassmannH.pure P.point)) (hy : HEq y (GrassmannH.pure Q.point)) :
    HEq (J.pairingSp (p := 0) emptyTangle emptyTangle emptyTangle x y)
      (GrassmannH.pure v.mark) := by
  apply (cast_heq v.composite (B.gluing.glue_empty s.outside h) _).mpr
  have hc := J.pairingEtch (p := 0) emptyTangle emptyTangle emptyTangle
    ((cast_heq P (B.gluing.glue_empty s.left h) x).mp hx)
    ((cast_heq Q (B.gluing.glue_empty s.right h) y).mp hy)
    (Grassmann.wedgeSign_empty _)
  rw [show (∅ ∆ ∅ : Grassmann.Support) = ∅ by simp, ←v.read] at hc
  exact hc

end GluedMark
end EasternComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option genSizeOf false

namespace EasternComparison

open _root_.CategoryTheory hiding Arrow
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.GrassmannH
  OAI.CategoryTheory.BigradedDG.Morita.Pointed Decomposition Skein.EnhancedSewing Skein.Collar
  Skein.SeamAction
open Skein.SpatialAlgebra

variable {D : PhasePair} {m : D.Reflection}
variable {Y : Manifold.Collars.OrientedManifold 2} {P Q R : BoundaryPiece Y}
variable (E : SplitDiagram (TermContext (BoundaryColor .lifted)) DGCat)

abbrev boundaryAction (Y : Manifold.Collars.OrientedManifold 2) :=
  (PathColor.mode (SurfacePoints .lifted Y) true).realize (actionDiagram _root_.id E)

abbrev pageAction (P : BoundaryPiece Y) : PointedAction (boundaryAction E Y) 0 :=
  ⟨P.front E, (P.vacuum E).label⟩

variable {E}

lemma positive_zero : positiveCount (0 : SurfacePoints .lifted Y) = 0 := by rfl

def spanTest (r : SewingAction m E) (S : Cutting P Q) :
    ComparisonTest (m.diskAction.closedCategory .lifted S.whole) emptyTangle positiveCount
      (pageAction E P) (pageAction E Q) where
  pairingData := r.pairingData S
  test := r.vacuum S
  zero := positive_zero

abbrev gluedModule (m : D.Reflection) (S : Cutting P Q) :=
  CategoryTheory.BigradedDG.Morita.PointedLeftModule (m.diskAction.closedCategory .lifted S.whole)
    emptyTangle

/-- Chart to a positive chamber. -/
def pageChart (l : ReflectionData m E) (P : BoundaryPiece Y) :
    PointedFunctor (chamberCategory m.diskAction P.chamber) (pageAction E P).pointedCategory :=
  chart l.modelComparison (P.vacuum E)

lemma pagePointedEquivalence (l : ReflectionData m E) (P : BoundaryPiece Y) :
    PointedEquivalence (l.comparisonFamily P 0) (P.vacuum E) (pageChart l P) :=
  ⟨chart_iso l.modelComparison (P.vacuum E), chart_hasPureMark l.modelComparison (P.vacuum E)⟩

abbrev reverseOrientationPage (R : PhasedCategories) (P : BoundaryPiece Y) :
    PointedFunctor (chamberCategory R P.negChamber) (chamberCategory R P.chamber).op :=
  (P.reversePiece R (0 : SurfacePoints .lifted Y)).pointed emptyTangle

namespace SpanTest

variable (r : SewingAction m E)

abbrev map (P : BoundaryPiece Y) := pageChart r.toReflectionData P

variable (S : Cutting P Q)

lemma reads
    {U : SegalKernel (Q.front E) (P.front E)}
    {h : gluedModule m S}
    (s : (r.pairingData S).Corresponds h.bimodule U)
    (x : SegalKernel.VertexClass U 0 (Q.vacuum E).label (P.vacuum E).label) :
    s.toModuleClass (r.vacuum S) x = pure h.point ↔
      HEq (r.evaluatePair S s (P.vacuum E) (Q.vacuum E) x) (pure h.point) :=
  let e := r.evaluatePair_vacuum S s x
  ⟨fun a => e.trans (heq_of_eq a), fun a => eq_of_heq (e.symm.trans a)⟩

lemma evaluatesMark {h : gluedModule m S}
    (f : (spanTest r S).ModuleRealization h) :
    HEq (r.evaluatePair S f.realization (P.vacuum E) (Q.vacuum E) f.kernel.markedComponent)
      (pure h.point) :=
  (reads r S (h := h) f.realization f.kernel.markedComponent).mp f.evaluatesMark

lemma bimoduleClass {h : gluedModule m S}
    (f : (spanTest r S).ModuleRealization h) :
    ((chamberGluing gluingSystem m.diskAction S.split).kernel ≫ᶜ h.kernelClass).split =
      (reverseOrientationPage m.diskAction P).kernel ≫ᶜ
        ((SpanTest.map r Q).kernel ≫ᶜ f.kernel.bimoduleClass ≫ᶜ
            (SpanTest.map r P).rightAdjoint).transpose := by
  have e : h.kernelClass = kernelClass h.bimodule (PureMark.ofClass h.point_degree) :=
    (kernelClass_halo ..).symm
  rw [e]
  exact (pagePointedEquivalence r.toReflectionData P).split_eq
    (D := r.toReflectionData.indexedModule S 0)
    (pagePointedEquivalence r.toReflectionData Q)
    (gluingSystem.glue_empty S.split .lifted) positive_zero (r.jointAction S f.realization 0)
    f.kernel.mark (PureMark.ofClass h.point_degree)
    ((heq_of_eq (r.jointAction_sp S f.realization (P.vacuum E) (Q.vacuum E) f.kernel.markedComponent)).trans (evaluatesMark r S f))

end SpanTest

namespace SpanTest

variable {M : Manifold.Collars.OrientedBody Y.toOpenManifold}
  {e : Orientation.boundary M.toRegionOver M.orientation = Y.orientation.neg}
  (r : SewingAction m E)
  (S : Cutting P (BoundaryPiece.ofEast M e))
  (T : Cutting (BoundaryPiece.ofEast M e) R)
  (W : Cutting P R)

variable {h : gluedModule m S} {g : gluedModule m T}

abbrev CompatibleMarks (h : gluedModule m S) (g : gluedModule m T) :=
  GluedMark h g (r.compositeModule (seamStitch S T W) h.bimodule g.bimodule)

variable (v : CompatibleMarks r S T W h g)

local notation "Pₘ" => BoundaryPiece.ofEast M e

def lift (f : (spanTest r S).ModuleRealization h) (l : (spanTest r T).ModuleRealization g) :
    (spanTest r W).ModuleRealization v.composite where
  kernel := KernelGluing.glue (W := pageAction E Pₘ) (r.segal Pₘ) f.kernel l.kernel
  realization := r.compositeIntertwiner S T W f.realization l.realization
  evaluatesMark :=
    (reads r W (h := v.composite) (r.compositeIntertwiner S T W f.realization l.realization)
      (SegalKernel.pairVertexClasses (r.segal Pₘ) l.kernel.markedComponent f.kernel.markedComponent)).mpr <|
        (heq_of_eq (r.coupleSp S T W f.realization l.realization
          (P.vacuum E) ((Pₘ).vacuum E) (R.vacuum E)
          f.kernel.markedComponent l.kernel.markedComponent).symm).trans <|
            GluedMark.pairMark_heq v
              (r.evaluatePair S f.realization (P.vacuum E) ((Pₘ).vacuum E) f.kernel.markedComponent)
              (r.evaluatePair T l.realization ((Pₘ).vacuum E) (R.vacuum E) l.kernel.markedComponent)
              (evaluatesMark r S f) (evaluatesMark r T l)

end SpanTest
namespace SpanTest

variable (r : SewingAction m E)

abbrev reversedPage (P : BoundaryPiece Y) :
    PointedFunctor (chamberCategory m.diskAction P.negChamber)
      (pageAction E P).pointedCategory.op :=
  reverseOrientationPage m.diskAction P ≫ᵥ (SpanTest.map r P).op

lemma bimoduleClass' (S : Cutting P Q) {h : gluedModule m S}
    (f : (spanTest r S).ModuleRealization h) :
    ((chamberGluing gluingSystem m.diskAction S.split).kernel ≫ᶜ h.kernelClass).split =
      (reversedPage r P).kernel ≫ᶜ ((SpanTest.map r Q).kernel ≫ᶜ
          f.kernel.bimoduleClass).transpose := by
  rw [bimoduleClass r S f, ← KernelClass.assoc (SpanTest.map r Q).kernel,
      KernelClass.transpose_compose, reversedPage,
    PointedFunctor.kernel_compose, PointedFunctor.kernel_op, KernelClass.assoc]

/-- Two marked inputs, regions flown. -/
structure SpanGluing (S : Cutting P Q) (T : Cutting Q R) (W : Cutting P R)
    (h : gluedModule m S) (g : gluedModule m T) (d : gluedModule m W) where
  host : RepresentedKernel (spanTest r S).pairing
  guest : RepresentedKernel (spanTest r T).pairing
  composite : RepresentedKernel (spanTest r W).pairing
  compatible : (KernelGluing.composition (W := pageAction E Q) (r.segal Q) (pageAction E P) (pageAction E R)).CompatibleComposition host guest composite
  left :
    ((chamberGluing gluingSystem m.diskAction S.split).kernel ≫ᶜ h.kernelClass).split =
      (reversedPage r P).kernel ≫ᶜ ((SpanTest.map r Q).kernel ≫ᶜ host.kernel.bimoduleClass).transpose
  right :
    ((chamberGluing gluingSystem m.diskAction T.split).kernel ≫ᶜ g.kernelClass).split =
      (reverseOrientationPage m.diskAction Q).kernel ≫ᶜ ((SpanTest.map r R).kernel ≫ᶜ guest.kernel.bimoduleClass ≫ᶜ (SpanTest.map r Q).rightAdjoint).transpose
  composite_eq : d.kernelClass = (spanTest r W).comparisonKernel ≫ᶜ composite.moduleClass

def exists_spanGluing {M : Manifold.Collars.OrientedBody Y.toOpenManifold}
    {e : Orientation.boundary M.toRegionOver M.orientation = Y.orientation.neg}
    (S : Cutting P (BoundaryPiece.ofEast M e))
    (T : Cutting (BoundaryPiece.ofEast M e) R)
    (W : Cutting P R)
    {h : gluedModule m S} {g : gluedModule m T} (v : CompatibleMarks r S T W h g) :
    SpanGluing r S T W h g v.composite :=
  let f := (spanTest r S).realizeModule h
  let l := (spanTest r T).realizeModule g
  let q := lift r S T W v f l
  ⟨f.toRepresentedKernel, l.toRepresentedKernel, q.toRepresentedKernel, rfl, bimoduleClass' r S f,
      bimoduleClass r T l, q.kernelClass_eq⟩

def of_gluing {b : OpenManifold 2} {H G J : Manifold.Collars.OrientedManifold 3}
    {L M N : Manifold.Collars.OrientedBody b}
    (w : CutTriple H G J L M N)
    (h : CategoryTheory.BigradedDG.Morita.PointedLeftModule (m.diskAction.closedCategory .lifted H)
        emptyTangle)
    (g : CategoryTheory.BigradedDG.Morita.PointedLeftModule (m.diskAction.closedCategory .lifted G)
        emptyTangle)
    (v : GluedMark h g (r.compositeModule w h.bimodule g.bimodule)) :
    SpanGluing r w.pairL w.pairR w.pair h g v.composite :=
  exists_spanGluing r w.pairL w.pairR w.pair v

end SpanTest
end EasternComparison

end

end OAI.Geometry.ExoticSphere

/-! East exterior instance of the three high-arm calculation. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option genSizeOf false

namespace EasternComparison

open _root_.CategoryTheory hiding Arrow
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.GrassmannH
  OAI.CategoryTheory.BigradedDG.Morita.Pointed Decomposition Skein.EnhancedSewing Skein.Collar
  Skein.SeamAction
open Skein.SpatialAlgebra

open Charge.ExteriorAction AnnularWords Sweep

namespace SpanComposition

variable {D : PhasePair} {μ : D.Reflection} {r : HeightSplitting}
variable {E : SplitDiagram (TermContext (BoundaryColor .lifted)) DGCat} (g : SewingAction μ E)

namespace Three

abbrev mid (r : HeightSplitting) := (matchChamber r).cell.side

variable (w : BoundaryCuts r.polygon)

abbrev leftPairing := (spanTest g w.pairL).pairing

abbrev rightPairing := (spanTest g w.pairR).pairing

abbrev compositePairing := (spanTest g w.pair).pairing

abbrev m (r : HeightSplitting) :
    PointedFunctor (pointedMatch μ.diskAction r) (pageAction E (mid r)).pointedCategory :=
  SpanTest.map g (mid r)

abbrev t :
    PointedFunctor (chamberCategory μ.diskAction (slotChamber r))
      (pageAction E w.rightPage).pointedCategory :=
  SpanTest.map g w.rightPage

def RealizesKernel (z : PointedFunctor (negativeCategory μ.diskAction r)
      (compositePairing g w).targetPointed) :
    Prop :=
  (spanTest g w.pair).comparisonKernel = z.kernel

end Three
open Three

variable (C : SewingOperations μ)
local notation "g₀" => C.sewingAction PhaseMode.lifted

variable {K : Skein.BallOperations} {Q : FilmEvaluation K μ.diskAction}
  {P : SeamDecomposition r} {b : BarDecomposition P} {c : CapDecomposition b}
  {s : Detection.SewnEvaluation Q} {e : EastCharts c} {σ : Width.PageRows μ.diskAction e}
  (β : Width.PageLocalization s e σ)

local notation "wd" => s.polygonGluing r

def compatibleMark :
    GluedMark (BarModule β) (Charge.ExteriorAction.Cap s e) (s.joinEast e β.page) :=
  ⟨(westModule β).point, (westModule β).point_degree, westModule_read β⟩

def spanGluing (hs : s.sewing = C.sewing) :
    SpanTest.SpanGluing g₀ (wd).pairL (wd).pairR (wd).pair
      (BarModule β) (Charge.ExteriorAction.Cap s e) (westModule β) := by
  cases s with
  | mk sew tray paste =>
    change sew = C.sewing at hs
    subst sew
    let s : Detection.SewnEvaluation Q := ⟨C.sewing, tray, paste⟩
    exact SpanTest.of_gluing g₀ (s.polygonGluing r).toCutTriple (BarModule β)
      (Charge.ExteriorAction.Cap s e) (compatibleMark β)

def east (hs : s.sewing = C.sewing)
    (z : PointedFunctor (negativeCategory μ.diskAction r) (compositePairing g₀ wd).targetPointed)
    (hz : RealizesKernel g₀ wd z) :
    GluingData (Z := compositePairing g₀ wd) β (m g₀ r) (t g₀ wd) z (leftPairing g₀ wd)
      (rightPairing g₀ wd) :=
  let f := spanGluing C β hs
  { adjoint_comp := (pagePointedEquivalence (g₀).toReflectionData (mid r)).iso.morita.rightAdjoint_kernel
    segal := (g₀).segal (mid r)
    host := f.host
    guest := f.guest
    composite := f.composite
    comp_eq := f.compatible
    w := SpanTest.reversedPage g₀ (wd).leftPage
    left := by rw [hs]; exact f.left
    right := by rw [hs]; exact f.right
    realizesGluedMark := by unfold RealizesKernel at hz; rw [← hz]; exact f.composite_eq }

end SpanComposition
end EasternComparison

end

end OAI.Geometry.ExoticSphere
