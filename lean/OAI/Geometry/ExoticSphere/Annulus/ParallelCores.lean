import OAI.Algebra.ArcAlgebra.MatchingBasis
import OAI.Algebra.Graded.KoszulDuality.HochschildComparison
import OAI.Geometry.ExoticSphere.Annulus.CapPairing
import OAI.Geometry.ExoticSphere.Annulus.CoreFamilies
import OAI.Geometry.ExoticSphere.Annulus.MixedDiagrams
import OAI.Geometry.ExoticSphere.Annulus.Reflection
import OAI.Geometry.ExoticSphere.Annulus.WebRepresentation
import OAI.Geometry.ExoticSphere.Diagram.GenericPerturbation
import OAI.Geometry.ExoticSphere.Excision.SeamBalance
import OAI.Geometry.ExoticSphere.Holonomy.GeneratedLabels
import OAI.Geometry.ExoticSphere.MeridianTrace.DiagonalResolution
import OAI.Geometry.ExoticSphere.MeridianTrace.SheetTraces
import OAI.Geometry.ExoticSphere.PageResolution.RotatedRows
import OAI.Geometry.Manifold.PlanarMulticurve.NestedCircles
import OAI.Geometry.Skein.SolidTorus.ParallelPowers
import OAI.Geometry.Skein.SpatialAlgebra.ForgetfulTransport

/-!
Compute Hochschild homology after cutting the annulus. The cyclic trace identifies degree-zero
morphisms between parallel cores with web intertwiners.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Annulus.ParallelCores.Hochschild
open Skein Skein.TangleCategory Skein.SignedDisk MeridianTrace AnnularWords Skein.EnhancedSewing
  OAI.CategoryTheory.DG
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

structure DegreeZeroBasis {X : Cochain} {I : Type} (x : I → Morita.Cohomology X) : Prop where
  basis : LinearIndependent ℂ x
  span (u : Morita.Cohomology X) : Morita.Homogeneous 0 u → u ∈ Submodule.span ℂ (Set.range x)
  support (d) (u : Morita.Cohomology X) : Morita.Homogeneous d u → u ≠ 0 →
    d.1 ≤ 0 ∧ 0 ≤ d.2 ∧ (d.2 = 0 → d.1 = 0)

lemma DegreeZeroBasis.transport {X Y : Cochain} {I : Type} {x : I → Morita.Cohomology X}
    {y : I → Morita.Cohomology Y}
    (h : DegreeZeroBasis x) (g : IdentifiesClasses x y) : DegreeZeroBasis y := by
  obtain ⟨f, b, e⟩ := g
  obtain rfl : y = f.toLinearMap ∘ x := (funext e).symm
  refine ⟨?_, ?_, ?_⟩
  · exact h.basis.map' f.toLinearMap (LinearMap.ker_eq_bot.mpr b.injective)
  · intro u hu
    obtain ⟨v, rfl⟩ := b.2 u
    rw [Set.range_comp, ← Submodule.map_span]
    exact ⟨v, h.span v (f.reflects_degree b.1 hu), rfl⟩
  · intro d u hu nu
    obtain ⟨v, rfl⟩ := b.2 u
    exact h.support d v (f.reflects_degree b.1 hu) (fun h => nu (by rw [h, map_zero]))

abbrev fieldHH (F : Sector) (p q : OrderedConfig) : Cochain :=
  HochschildChains (F.field p q).underlying.toCategory

abbrev traceOfIdentity (F : Sector) (p q : OrderedConfig) :
    F.field p q → Morita.Cohomology (fieldHH F p q) :=
  HochschildChains.unitClass (F.field p q).underlying.toCategory

structure HhComputation (S : Sectors) where
  degreeZeroBasis (p q : OrderedConfig) : DegreeZeroBasis (fun i => traceOfIdentity S.zero.toSector p q (S.zero.matching i))
  homSupport' (p q : OrderedConfig) : HomSupport S (words p) (words q) (fieldHH S.zero.toSector p q)

variable {R : PhasedCategories} {K : BallOperations} {T : TangleOperations}

def CompatibleWithClosure (F : Sector) (V : TangleAction K T F) (r : FilmEvaluation K R) :=
  ∀ p q, IdentifiesClasses (fun a : DiskTangle p q => sheetValue r a)
    (fun a => traceOfIdentity F p q (V.obj a))

theorem hh [BarGluing.HasTraceFormula]
    {c : FilmComposition K} {z : Placements K}
    {F : Sector} {V : TangleAction K z.toTangleOperations F}
    {M : TangleComparison c z V} (h : WebComparison M) (s : DiskExtension h.base)
    {r : FilmEvaluation K R} (o : MeridianModel z.toTangleOperations s.categories r) :
    CompatibleWithClosure F V r := by
  intro p q
  let D := (h.base.diagramCategory p.config q.config).bundled
  refine (o.agrees_with_unitClass p q).trans ?_
  refine IdentifiesClasses.trans ?_ (ArrowIdentifiesClasses (S := D) (T := F.field p q)
    (h.read p q) (h.readFF _ _) (V.gen _ _))
  exact (ArrowIdentifiesClasses (S := D) (T := (s.categories.cell p.config q.config).bundled)
    (s.diskComparison p.config q.config) (s.cmpFF _ _) (fun _ l x => l x)).symm

lemma AdditiveInvariant.trace {S : Morita.BundledCategory} {X : Cochain}
    (f : Morita.CohomologyMap (HochschildChains S.underlying.toCategory) X) :
    ParallelCores.AdditiveInvariant (fun x : S => f (HochschildChains.unitClass _ x)) where
  zero _ h := by rw [HochschildChains.unitClass_eq_zero h,map_zero]
  shift v := by rw [HochschildChains.unitClass_shift v,map_smul]
  open' v := by rw [HochschildChains.merge v,map_add]

variable {S : Sectors} {V : TangleAction K T S.zero.toSector} {r : FilmEvaluation K R}

def traceBasis (u : CompatibleWithClosure S.zero.toSector V r) (d : HhComputation S) :
    TraceBasis S V r := by
  let f := fun p q => (u p q).symm.choose
  have b := fun p q => (u p q).symm.choose_spec.1
  let tap (p q : OrderedConfig) (x : S.zero.field p q) :=
    f p q (traceOfIdentity S.zero.toSector p q x)
  have sharp (p q : OrderedConfig) : DegreeZeroBasis (fun i => tap p q (S.zero.matching i)) :=
    (d.degreeZeroBasis p q).transport ⟨f p q, b p q, fun _ => rfl⟩
  exact {
    close := tap
    add := fun p q => AdditiveInvariant.trace (f p q)
    graded := fun p q _ => (f p q).map_degree HochschildChains.graded
    sheet := fun {p q} => (u p q).symm.choose_spec.2
    independent := fun p q => (sharp p q).basis
    span := fun p q => (sharp p q).span
    concentration := fun p q => (sharp p q).support
    homSupport := fun p q =>
      (d.homSupport' p q).pull ((f p q).inv (b p q)) ((f p q).inv_bijective (b p q)) }

end Annulus.ParallelCores.Hochschild

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Annulus.ParallelCores.Hochschild

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG MeridianTrace
  OAI.Algebra.Graded.KoszulDuality

section
open MeridianTrace.DiagonalResolution OAI.Algebra.Graded.KoszulDuality.Hochschild

variable {I : Type} {C : PositiveCategory I}

def label : Loop C → I
  | @CyclicBasis.w _ _ _ i _ _ _ => i

lemma bubble_origin (y : Loop C) (h : Hochschild.degree y = 0) :
    ⌜y⌝ = unitCycle C (label y) := by
  cases y with
  | w a p =>
    cases p with
    | nil =>
      have e : C.q a = 0 := by simpa [Hochschild.degree,Path.degree,Path.intDegree] using congrArg Prod.snd h
      rw [C.unique _ e]; rfl
    | cons =>
      have u := congrArg Prod.fst h
      simp [Hochschild.degree, Path.degree, Path.len] at u
      omega

def constantLoop (C : PositiveCategory I) (a : Coefficients I) : Coefficients (Loop C) :=
  extend a (unitCycle C)

lemma constantLoop_closed (a : Coefficients I) :
    extend (constantLoop C a) C.hochschildComplex.d = 0 := by
  rw [constantLoop, extend_extend, ← extend_const_zero a]
  exact extend_congr fun i _ => clear_closed C i

lemma constantLoop_cls (C : PositiveCategory I) (a : Coefficients I) :
    C.hochschildComplex.cls _ (constantLoop_closed a) = extend a (unitClass C) := by
  induction a using coefficients_ind with
  | zero =>
    rw [extend_zero]
    exact (BasedComplex.cls_congr (extend_zero _)).trans (BasedComplex.cls_zero'
        (h := extend_zero _))
  | add a b ha hb =>
    rw [extend_add, ← ha, ← hb, ← BasedComplex.cls_add]
    exact BasedComplex.cls_congr (extend_add ..)
  | smul c a ha =>
    rw [extend_smul, ← ha, ← BasedComplex.cls_smul]
    exact BasedComplex.cls_congr (extend_smul ..)
  | ket i =>
    rw [extend_basisVec]
    exact BasedComplex.cls_congr (extend_basisVec ..)

/-- Origin basis and support inequalities. -/
lemma clearDegreeZeroBasis (C : PositiveCategory I) : DegreeZeroBasis (unitClass C) where
  basis := by
    rw [linearIndependent_iff]
    intro a ha
    rw [← extend_eq, ← constantLoop_cls] at ha
    have w : C.hochschildComplex.IsHomogeneous 0 (constantLoop C a) :=
      BasedComplex.IsHomogeneous.extend fun _ _ => BasedComplex.IsHomogeneous.basisVec (by simp [Hochschild.degree, Path.degree, Path.intDegree])
    have p : SupportedOn (constantLoop C a) CyclicBasis.Positive :=
      SupportedOn.extend fun _ _ => SupportedOn.basisVec trivial
    obtain ⟨x, u, v, e⟩ := positive_fill w p ha
    obtain rfl : x = 0 := SupportedOn.empty fun i hi => by
      have h := (loop_degree_bounds (v i hi)).1
      rw [show Hochschild.degree i = _ from u i hi] at h
      norm_num [totalDegree, homShift] at h
    have eq : extend (constantLoop C a) (fun y => basisVec (label y)) = a := by
      refine Eq.trans ?_ (extend_id _)
      rw [constantLoop, extend_extend]
      exact extend_congr fun _ _ => extend_basisVec ..
    rw [← e, extend_zero, extend_zero] at eq
    exact eq.symm

  span u hu := by
    obtain ⟨a, _, w, _, rfl⟩ := Hochschild.positive_rep hu
    let b := extend a (fun y => basisVec (label y))
    have e : constantLoop C b = a := by
      rw [constantLoop, show b = _ from rfl, extend_extend]
      exact (extend_congr fun y hy =>
          (extend_basisVec ..).trans (bubble_origin y (w y hy)).symm).trans (extend_id ..)
    have t := constantLoop_cls C b
    exact ((BasedComplex.cls_congr e.symm).trans t).symm ▸
      roll_mem _ (fun i _ => Submodule.subset_span ⟨i, rfl⟩)
  support d u hu nu := by
    obtain ⟨a, _, w, p, rfl⟩ := Hochschild.positive_rep hu
    obtain ⟨y, hy⟩ : ∃ y, a y ≠ 0 := by
      by_contra! f
      exact nu ((BasedComplex.cls_congr (show a = 0 from Finsupp.ext f)).trans
          (BasedComplex.cls_zero' (h := extend_zero _)))
    obtain ⟨h, g⟩ := loop_degree_bounds (p y hy)
    rw [show Hochschild.degree y = _ from w y hy] at h g
    unfold totalDegree at h
    omega

end

section

open _root_.CategoryTheory OAI.CategoryTheory.DG MeridianTrace.DiagonalResolution
variable {I : Type} {T : Morita.BundledCategory} {x : I → T}

lemma trace_of_generators (h : T.Generates x) :
    IdentifiesClasses (HochschildChains.unitClass (T.underlying.restrict x).toCategory)
      (fun i => HochschildChains.unitClass T.underlying.toCategory (x i)) := by
  let f : (T.underlying.restrict x).toCategory ⟶ T.underlying.toCategory :=
    { obj := x, map := fun i j => 𝟙 (T.homComplex (x i) (x j)),
      map_comp := fun _ _ => rfl, map_unit := fun _ => rfl }
  exact HochschildChains.unitClass_natural f ⟨fun i j => WeakEq.id (T.homComplex (x i) (x j)), h⟩

lemma mark_of_generators {C : PositiveCategory I} (h : T.Generates x)
    (g : HomologyModel C (T.underlying.restrict x)) :
    IdentifiesClasses (unitClass C) (fun i => HochschildChains.unitClass T.underlying.toCategory
        (x i)) :=
  (unitClass_on_basis C).symm.trans <|
    (ArrowIdentifiesClasses (S := C.dg.bundled) (T := (T.underlying.restrict x).bundled)
      g.fromGraded g.fromGraded_ff (fun _ f => f)).trans (trace_of_generators h)

lemma empty_trace_of_generators [IsEmpty I] (h : T.Generates x) :
    Subsingleton (Morita.Cohomology (HochschildChains T.underlying.toCategory)) := by
  obtain ⟨p, b, _⟩ := trace_of_generators h
  suffices ∀ u : HochschildChains (T.underlying.restrict x).toCategory, u = 0 by
    have h0 (y : Morita.Cohomology (HochschildChains (T.underlying.restrict x).toCategory)) :
        y = 0 := by
      obtain ⟨v, _, rfl⟩ := Cochain.surj _ y
      exact (Cochain.cl_congr _ (this v)).trans (Cochain.cl_zero _ (map_zero _))
    constructor
    intro a c
    obtain ⟨u, rfl⟩ := b.2 a
    obtain ⟨v, rfl⟩ := b.2 c
    rw [h0 u, h0 v]

  exact meridianProjection_lin_ext (resolvedModule (HochschildChains.diagonalModule
        (T.underlying.restrict x).toCategory)) LinearMap.id 0 (fun i => isEmptyElim (α := I) i)

end

open Skein.SignedDisk OAI.Algebra.ArcAlgebra MeridianTrace.DiagonalResolution

abbrev sectorHH (S : Sectors) (r s : BoundaryList) :=
  HochschildChains (S.zero.cell r s).underlying.toCategory

lemma sector_classes_eq (S : Sectors) (r s : BoundaryList) [HasMultiplicativeFiltration] {n}
    (f : MatchingBoundary n r s) :
    IdentifiesClasses (unitClass f.matchingCategory)
      (fun i => HochschildChains.unitClass (S.zero.cell r s).underlying.toCategory
          (S.zero.matching i)) :=
  mark_of_generators (S.zero.gen r s) (f.onMatches S)

lemma coreHH_equiv (S : Sectors) (r s : BoundaryList) [HasMultiplicativeFiltration] {n}
    (f : MatchingBoundary n r s) :
    HomologyIso (hochschildComplex (dyckCategory n)) (sectorHH S r s) := by
  have g := S.zero.gen r s
  obtain ⟨p, b, _⟩ := mark_of_generators (T := S.zero.cell r s)
    (fun P h => g P (fun i => by obtain ⟨j, rfl⟩ := f.equiv.surjective i; exact h j))
    (f.homologyModel S)
  exact ⟨p, b⟩

def sectorReading (S : Sectors) (r s : BoundaryList) {n} (f : MatchingBoundary n r s) :
    JetBounds.HochschildComparison S n (sectorHH S r s) := by
  letI := hasMultiplicativeFiltration S.formal
  let a := MatchingBoundary.strip n
  let g := a.onMatches S
  let b := Classical.choice g.exists_hochschildModel
  have v : HomologyIso b.hochschild (sectorHH S [] (JetBounds.strip n)) := by
    obtain ⟨p, u, _⟩ := sector_classes_eq S _ _ a
    exact (g.hochschild_homologyIso b).trans ⟨p, u⟩
  have e : HomologyIso (sectorHH S r s) b.hochschild :=
    ((coreHH_equiv S _ _ f).symm.trans (coreHH_equiv S _ _ a)).trans v.symm
  exact ⟨b, e.choose, e.choose_spec⟩

open AnnularWords

lemma sectorSupport (p : OrderedConfig) :
    size p.boundaryList = (words p).n ∧ charge p.boundaryList = (words p).weight := by
  constructor
  · rw [size, List.filter_eq_self.mpr (by
      intro x hx; obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hx; rfl)]
    exact List.length_ofFn
  · rw [charge, OrderedConfig.boundaryList, List.map_ofFn, List.sum_ofFn]
    rfl

lemma joined (p q : OrderedConfig) (e : (words p).weight = (words q).weight)
    {n} (h : (words p).n + (words q).n = 2*n) :
    MatchingBoundary n p.boundaryList q.boundaryList :=
  ⟨by rw [(sectorSupport _).1, (sectorSupport _).1, h], by rw [(sectorSupport _).2, (sectorSupport _).2, e]⟩

lemma unbalancedSector (p q : OrderedConfig) (e : (words p).weight ≠ (words q).weight) :
    IsEmpty (Skein.SignedDisk.PlanarMatching p.boundaryList q.boundaryList) :=
      ⟨fun x => e (by rw [← (sectorSupport p).2, ← (sectorSupport q).2, x.ok])⟩

def computeHH (S : Sectors) : HhComputation S where
  degreeZeroBasis p q := by
    by_cases e : (words p).weight = (words q).weight
    · let n := ((words p).n + (words q).n) / 2
      have f := joined p q e (n := n) (by have := (words p).parity; have := (words q).parity; omega)
      let := hasMultiplicativeFiltration S.formal
      exact (clearDegreeZeroBasis f.matchingCategory).transport (sector_classes_eq S _ _ f)
    · have := unbalancedSector p q e
      have : Subsingleton (Morita.Cohomology (fieldHH S.zero.toSector p q)) :=
        empty_trace_of_generators (S.zero.gen p.boundaryList q.boundaryList)
      exact {
        basis := linearIndependent_empty_type
        span u _ := by rw [Subsingleton.elim u 0]; exact Submodule.zero_mem _
        support _ u _ ne := (ne (Subsingleton.elim ..)).elim }
  homSupport' p q := {
    read := fun _ e h => sectorReading S _ _ (joined p q e h)
    vacant := fun e => by have := unbalancedSector p q e; exact empty_trace_of_generators (S.zero.gen p.boundaryList q.boundaryList)
  }

end Annulus.ParallelCores.Hochschild

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Annulus.ParallelCores.Hochschild
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG MeridianTrace
open Skein Skein.TangleCategory Skein.SignedDisk AnnularWords Skein.EnhancedSewing
  OAI.CategoryTheory.DG

variable {K : BallOperations} {z : Placements K} {c : FilmComposition K}
    {V : TangleAction K z.toTangleOperations webSectors.zero.toSector}
    {M : TangleComparison c z V}
    {R : PhasedCategories} {r : EnhancedSewing.FilmEvaluation K R}

lemma generatorsDetermineMaps_of_framingComparison (d : TangleCategory.FramingComparison V) : GeneratorsDetermineMaps V := by
  intro p q W _ _ f g hf hg e x
  induction d.generates p q x with
  | start i => exact e i
  | zero x h => rw [hf.zero x h,hg.zero x h]
  | shift _ t ih => rw [hf.shift t, ih, hg.shift t]
  | cone u _ _ ha hb => rw [hf.open' u,ha,hb,hg.open' u]

def cyclicTraceOfHH {S : Morita.BundledCategory} {X : Cochain}
    (p : Morita.CohomologyMap (HochschildChains S.underlying.toCategory) X) :
    CyclicTrace (fun x : S => p (HochschildChains.unitClass _ x)) where
  trace x := p.toLinearMap.comp (HochschildChains.includeClass S.underlying.toCategory x).toLinearMap
  one _ := rfl
  cycle {x y u v g} h k := by
    change p (HochschildChains.includeClass S.underlying.toCategory y (u ⋄ v)) =
      sign ℂ g • p (HochschildChains.includeClass S.underlying.toCategory x (v ⋄ u))
    rw [HochschildChains.rotate (A := S.underlying.toCategory) h k, HochschildChains.koszulSign_neg_self,
        map_smul]

def toAnnularCalculus [BarGluing.HasTraceFormula] (d : TangleCategory.FramingComparison V)
    (h : WebComparison M) (s : DiskExtension h.base)
    (o : MeridianModel z.toTangleOperations s.categories r) :
    AnnularWebCalculus V r :=
  (traceBasis (S := webSectors) (V := V) (hh h s o) (computeHH webSectors)).annularWebCalculus
    (fun p q => cyclicTraceOfHH (S := webSectors.zero.field p q) ((hh h s o p q).symm.choose))
    (generatorsDetermineMaps_of_framingComparison d)

end Annulus.ParallelCores.Hochschild

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus
open Decomposition Skein.EnhancedSewing AnnularWords Holonomy

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions
attribute [local irreducible] Excision.Chamber.chamberExtension

namespace ParallelCores

def cutTraceData :
    MeridianTrace.MeridianModel Skein.SignedDisk.tanglePlacements.toTangleOperations
      Excision.chamberTheory.categories Excision.cylinderAction.eval_phasedFilm :=
  CapPairing.pairedComparison (T := Excision.Seam.movieAction .bare)
    (P := Excision.Cylinder.movieEvaluation) (R := Excision.Chamber.reflection)
    (Excision.Seam.erasureExcision .bare)
    (Excision.Chamber.enhancedModel.comparisonSpan .bare) (fun _ _ _ => rfl)
      (Excision.Seam.has_reflectedAdjoints .bare)
    (Skein.SignedDisk.Cylinder.movieRealization.skeinPresentation .bare)
      Skein.SignedDisk.tanglePlacements.toTangleOperations

def annularWebCalculus :
    AnnularWebCalculus Skein.SignedDisk.tangleCategories.tangleAction
      Excision.cylinderAction.eval_phasedFilm :=
  Hochschild.toAnnularCalculus Skein.SignedDisk.markedRealization.toFramingComparison
    Excision.markedDiskTheory Excision.chamberTheory cutTraceData

theorem traces : Excision.Chamber.reflection.forgetfulTransport.Traces Excision.phaseLift :=
  fun s => Excision.Chamber.reflection.forgetfulTransport_drop_h s

theorem eval_lift (h : PhaseMode) :
    TransportsEvaluation (r := Excision.cylinderAction.eval_phasedFilm)
      (Excision.Monodromy.liftFamily Excision.Chamber.reflection h)
      Excision.Cylinder.movieEvaluation :=
  Excision.Monodromy.liftFamily_transportsEvaluation Excision.Chamber.reflection (h := h)
    (r := Excision.cylinderAction.eval_phasedFilm) (p := Excision.Cylinder.movieEvaluation)
    (fun {_} {x y} j => Excision.Seam.evaluation_trace (x := x) (y := y) j)

def orderedReadout :
    {z : RespectsMotion disk (Excision.Monodromy.liftFamily Excision.Chamber.reflection .bare) //
        z.toStrandRepresentation.TensorCompatible} :=
  FramedConfigurations.orderedReadout_of_paths (Excision.Chamber.reflection.cylinderRealization _)
    (Excision.Monodromy.flat Excision.Chamber.reflection _)
    Skein.SignedDisk.markedRealization.toFramingComparison annularWebCalculus
      annularWebCalculus.webCalculus.representation (eval_lift _)

def diagrams : PageResolution.DiagramData MixedDiagrams.diagramActions where
  operations := MixedDiagrams.diagramSystem
  forgetFullyFaithful := MixedDiagrams.faithfulOnVented
  bareEvaluation := MixedDiagrams.mixedEvaluation
  diagramInduction := Diagram.diagramInduction
  rowInvariance := PageResolution.rowInvariance MixedDiagrams.diagramSystem MixedDiagrams.faithfulOnVented MixedDiagrams.mixedEvaluation.toFramedDiagrams orderedReadout.val.toStrandRepresentation

theorem annular_generation :
    PageResolution.AnnularGeneration MixedDiagrams.diagramActions
      Excision.Chamber.reflection.forgetfulTransport Excision.bandAdjunctions.cylinderOps :=
  PageResolution.annularGeneration diagrams _ (Excision.Chamber.reflection.forgetfulTransport_ff
      Excision.Phase.liftDecomposition _ PageResolution.annulusBoundary_zero
      PageResolution.annulusBoundary_one)

end ParallelCores

def parallelCores : AnnularModel Excision.phaseLift.phased Excision.bandAdjunctions.cylinderOps :=
  ⟨models, ParallelCores.CoreFamily.cores MixedDiagrams.mixedEvaluation.toFramedDiagrams
    ParallelCores.annular_generation ParallelCores.traces (Excision.Monodromy.drops Excision.Chamber.reflection) ParallelCores.orderedReadout⟩

namespace ParallelCores

def diskReadout (h : PhaseMode) :
    DiskModelReader (Excision.Monodromy.liftFamily Excision.Chamber.reflection h)
      (parallelCores.model h) :=
  CoreFamily.readings MixedDiagrams.mixedEvaluation.toFramedDiagrams annular_generation traces
    (Excision.Monodromy.drops Excision.Chamber.reflection) orderedReadout h

theorem diskReadout_compatible :
    DiskModelReader.CompatibleErasure Excision.Chamber.reflection.forgetfulTransport diskReadout :=
  CoreFamily.compatibleWithErasure MixedDiagrams.mixedEvaluation.toFramedDiagrams annular_generation
    traces (Excision.Monodromy.drops Excision.Chamber.reflection) orderedReadout

def plateComparison : PlateComparison parallelCores :=
  FramedConfigurations.plateComparison (Excision.Chamber.reflection.cylinderRealization _)
    (Excision.Monodromy.flat Excision.Chamber.reflection _)
    _ annular_generation.erase_fullyFaithful parallelCores.model diskReadout

def coreHomSupport : CoreHomSupport Skein.SignedDisk.webSectors parallelCores :=
  plateComparison.coreHomSupport annularWebCalculus.toTraceBasis

theorem vacuum_retract : VacuumSummand.Split MixedDiagrams.mixedEvaluation :=
  VacuumSummand.split MixedDiagrams.diagramActions MixedDiagrams.mixedEvaluation
    (parallelCores.model .lifted) MixedDiagrams.tube_transfer
    Skein.SolidTorus.annularDomain_twiceFree

def pageFamily :
    PageResolution.PageFamily CategoryTheory.BigradedDG.perfectHulls Excision.phaseLift.phased :=
  (diagrams.pageFamily (parallelCores.model .bare)).choose

theorem compatiblePages :
    PageResolution.CompatiblePages MixedDiagrams.diagramActions (parallelCores.model .bare)
      pageFamily :=
  (diagrams.pageFamily (parallelCores.model .bare)).choose_spec

theorem compatibleWithErasure :
    CompatibleErasure diskReadout Excision.Chamber.reflection.forgetfulTransport where
  word_compatibility := diskReadout_compatible.forget_labels
  pts x := (diskReadout_compatible.pts x).symm
  matrix_erase p q f := (diskReadout_compatible.forget_matrix p q f).symm

def holonomyData : DiskModels Excision.Chamber.reflection where
  constraints := Excision.bandAdjunctions.cylinderOps
  diskModels := parallelCores.model
  readers := diskReadout
  compatibleErasure := compatibleWithErasure
  reversal := FramedConfigurations.Reflection.inversionComparison diskReadout traces diskReadout_compatible (Excision.Monodromy.flat Excision.Chamber.reflection _)
    (Excision.Chamber.reflection.cylinderRealization _) (Excision.Chamber.reflection.cylinderRealization _)

end ParallelCores
end Annulus

end

end OAI.Geometry.ExoticSphere
