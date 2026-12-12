import OAI.CategoryTheory.BigradedDG.Morita.ConeEmbedding
import OAI.Geometry.ExoticSphere.Annulus.ColoringMatrices
import OAI.Geometry.ExoticSphere.Annulus.CoreHomSupport
import OAI.Geometry.Skein.SignedDisk.ResolutionCube.SideFunctor
import OAI.Geometry.Skein.SignedDisk.WebSector.Generators

/-!
Stack or juxtapose planar webs before closing them on the annulus. The cyclic trace computes the
corresponding maps between parallel cores.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
namespace Annulus.ParallelCores
open Skein Skein.TangleCategory Skein.SignedDisk MeridianTrace AnnularWords Skein.EnhancedSewing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {R : PhasedCategories} {K : BallOperations} {T : TangleOperations}

private def along {S : Morita.BundledCategory} {x y z w} (e : x = z) (f : y = w) :
    Morita.CohomologyMap (S.homComplex x y) (S.homComplex z w) := by
  subst z w
  exact Morita.CohomologyMap.id _

private lemma along_apply {S : Morita.BundledCategory} {x y z w} (e : x = z) (f : y = w)
    (u : S.cohomology x y) :
    HEq (along e f u) u := by
  subst z w
  rfl

private def stackMap (R : PhasedCategories) (J : Juxtaposition T) (e : OrderedPair)
    (p p' q q' : OrderedConfig) :
    Morita.CohomologyMap (tensor ((PlateCategory R).homComplex (threadObj R p) (threadObj R p'))
        ((PlateCategory R).homComplex (threadObj R q) (threadObj R q')))
      ((PlateCategory R).homComplex (threadObj R (J.cat e p q)) (threadObj R (J.cat e p' q'))) :=
  (along (S := PlateCategory R) (threadObj_cat R J e p q) (threadObj_cat R J e p' q')).comp
    ((R.binaryOp (meridianPairAction R.emptyBoundaryOps e.toSplitPlace)).mapCohomology
    (i := (threadObj R p, threadObj R q)) (i' := (threadObj R p', threadObj R q')))

def join (R : PhasedCategories) (J : Juxtaposition T) (e : OrderedPair)
    (p p' q q' : OrderedConfig) :
    (PlateCategory R).cohomology (threadObj R p) (threadObj R p') →ₗ[ℂ] (PlateCategory R).cohomology
      (threadObj R q) (threadObj R q') →ₗ[ℂ]
      (PlateCategory R).cohomology (threadObj R (J.cat e p q)) (threadObj R (J.cat e p' q')) :=
  Morita.crossProduct.compr₂ (stackMap R J e p p' q q').toLinearMap

lemma join_eq (R : PhasedCategories) (J : Juxtaposition T) (e : OrderedPair)
    (p p' q q' : OrderedConfig) (u v) :
    HEq (join R J e p p' q q' u v) ((R.binaryOp (meridianPairAction R.emptyBoundaryOps
            e.toSplitPlace)).mapCohomology₂ u v) :=
  along_apply (S := PlateCategory R) (threadObj_cat R J e p q) (threadObj_cat R J e p' q') _

lemma join_graded (R : PhasedCategories) (J : Juxtaposition T) (e : OrderedPair)
    (p p' q q' : OrderedConfig) (g h u v) :
    Morita.Homogeneous g u → Morita.Homogeneous h v → Morita.Homogeneous (g+h)
      (join R J e p p' q q' u v) :=
  fun hu hv => (stackMap R J e p p' q q').graded (hu.crossProduct hv)

structure AnnularWebCalculus (V : TangleAction K T webSectors.zero.toSector)
    (r : FilmEvaluation K R) extends TraceBasis webSectors V r where
  webCalculus : WebCalculus words (threadObj R)
  evalWeb (p q : OrderedConfig) (x : Webs (words p) (words q)) :
    webCalculus.webClass p q x = close p q (ResolutionCube.webObject .special x)
  side (e : OrderedPair) (p p' q q' : OrderedConfig) (x y) :
    join R V.juxtaposition e p p' q q' (webCalculus.webClass p p' x) (webCalculus.webClass q q' y) =
      webCalculus.webClass (V.juxtaposition.cat e p q) (V.juxtaposition.cat e p' q') (x.side y
        (signedBoundary_of_cat (words_cat ..)) (signedBoundary_of_cat (words_cat ..)))

end Annulus.ParallelCores

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
namespace Annulus.ParallelCores
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

section Toll
variable {S T U : Morita.BundledCategory}
variable {V W X : Type}
variable [AddCommGroup V] [AddCommGroup W] [AddCommGroup X]
variable [Module ℂ V] [Module ℂ W] [Module ℂ X]

def DeterminesAdditiveMaps {I : Type} (actors : I → S) : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {f g : S → V},
    AdditiveInvariant f → AdditiveInvariant g → (∀ i, f (actors i) = g (actors i)) → ∀ x, f x = g x

/-- Cyclic rule for complementary degrees. -/
structure CyclicTrace (f : S → V) where
  trace (x : S) : S.cohomology x x →ₗ[ℂ] V
  one x : trace x (S.one x) = f x
  cycle {x y : S} {u : S.cohomology x y} {v : S.cohomology y x} {g} :
    Morita.Homogeneous g u → Morita.Homogeneous (-g) v → trace y (u ⋄ v) = sign ℂ g • trace x (v ⋄ u)

lemma AdditiveInvariant.post {f : S → V} (h : AdditiveInvariant f) (g : V →ₗ[ℂ] W) :
    AdditiveInvariant (fun x => g (f x)) where
  zero x hx := by rw [h.zero x hx,map_zero]
  shift j := by rw [h.shift j,map_smul]
  open' p := by rw [h.open' p,map_add]

lemma AdditiveInvariant.pre {f : T → V} (h : AdditiveInvariant f) (F : S ⥤₀ T) :
    AdditiveInvariant (fun x => f (F.obj x)) where
  zero x hx := h.zero _ (((Morita.toQuasiFunctor F).mapCohomology_one x).symm.trans
    ((congrArg (Morita.toQuasiFunctor F).mapCohomology hx).trans (map_zero _)))
  shift j := h.shift {
    val := (Morita.toQuasiFunctor F).mapCohomology j.val
    inv := (Morita.toQuasiFunctor F).mapCohomology j.inv
    gr := (Morita.toQuasiFunctor F).mapCohomology.graded j.gr
    grInv := (Morita.toQuasiFunctor F).mapCohomology.graded j.grInv
    cancel := ⟨by rw [← Morita.QuasiFunctor.mapCohomology_mul,j.cancel.1,Morita.QuasiFunctor.mapCohomology_one],
               by rw [← Morita.QuasiFunctor.mapCohomology_mul,j.cancel.2,Morita.QuasiFunctor.mapCohomology_one]⟩ }
  open' p := h.open' (Morita.Saturation.MappingCone.map p F)

open OAI.CategoryTheory.DGCat

theorem DeterminesAdditiveMaps.pair {I J : Type} {a : I → S} {b : J → T}
    (aa : DeterminesAdditiveMaps a) (bb : DeterminesAdditiveMaps b)
    (F : S.tensorProduct T ⥤₀ U) (B : V →ₗ[ℂ] W →ₗ[ℂ] X)
    {f : S → V} {g : T → W} {h : U → X}
    (tf : AdditiveInvariant f) (tg : AdditiveInvariant g) (th : AdditiveInvariant h)
    (act : ∀ i j, h (F.obj (a i, b j)) = B (f (a i)) (g (b j)))
    (x : S) (y : T) :
    h (F.obj (x, y)) = B (f x) (g y) := by
  let l (t : T) : S ⥤₀ U :=
    DGFunctor.comp F (DGFunctor.comp
      (DGFunctor.tensor (DGFunctor.id S.underlying.toCategory) (TensorUnit.point T.underlying.toCategory t))
      (DGFunctor.rightUnitorInv _))
  let r (s : S) : T ⥤₀ U :=
    DGFunctor.comp F (DGFunctor.comp
      (DGFunctor.tensor (TensorUnit.point S.underlying.toCategory s) (DGFunctor.id T.underlying.toCategory))
      (DGFunctor.leftUnitorInv _))
  exact bb (th.pre (r x)) (tg.post (B (f x))) (fun j =>
    aa (th.pre (l (b j))) (tf.post (B.flip (g (b j)))) (fun i => act i j) x) y

end Toll

open Skein Skein.TangleCategory Skein.SignedDisk MeridianTrace AnnularWords Skein.EnhancedSewing
variable {R : PhasedCategories} {K : BallOperations} {T : TangleOperations} {S : Sectors}
variable {V : TangleAction K T S.zero.toSector} {r : FilmEvaluation K R}

def GeneratorsDetermineMaps {F : Sector} (V : TangleAction K T F) : Prop :=
  ∀ p q, DeterminesAdditiveMaps (V.obj (p := p) (q := q))

namespace TraceBasis
variable (s : TraceBasis S V r)

abbrev HasTraces (s : TraceBasis S V r) := ∀ p q, CyclicTrace (s.close p q)

lemma unit (p : OrderedConfig) :
    s.close p p (S.zero.through p.boundaryList) = (PlateCategory R).one _ :=
  ((s.add ..).iso (V.unit p)).trans ((s.sheet _).trans (sheetValue_id r _ (T.isUnit _)))

lemma stack (d : GeneratorsDetermineMaps V) (p q t : OrderedConfig) (x y) :
    s.close p t ((S.zero.stack p.boundaryList q.boundaryList t.boundaryList).obj (x, y)) =
      s.close q t y ⋄ s.close p q x := by
  let m := Composition.stack (J := V.juxtaposition) p q t
  refine DeterminesAdditiveMaps.pair (d p q) (d q t) (m.functor _)
    (PlateCategory R).underlying.mul.flip (s.add ..) (s.add ..) (s.add ..) ?_ x y
  intro a b
  rw [(s.add ..).iso (V.chainIso m a b), s.sheet, s.sheet, s.sheet]
  exact sheetValue_stack r T a b

lemma beside (d : GeneratorsDetermineMaps V) (e : OrderedPair) (p p' q q' : OrderedConfig) (x y) :
    s.close (V.juxtaposition.cat e p q) (V.juxtaposition.cat e p' q')
      (((Composition.beside (J := V.juxtaposition) e p p' q q').functor S.zero.toSector).obj
          (x, y)) =
      join R V.juxtaposition e p p' q q' (s.close p p' x) (s.close q q' y) := by
  let m := Composition.beside (J := V.juxtaposition) e p p' q q'
  refine DeterminesAdditiveMaps.pair (d p p') (d q q') (m.functor _)
    (join R V.juxtaposition e p p' q q') (s.add ..) (s.add ..) (s.add ..) ?_ x y
  intro a b
  rw [(s.add ..).iso (V.chainIso m a b), s.sheet, s.sheet, s.sheet]
  exact (eq_of_heq ((join_eq R V.juxtaposition e p p' q q' _ _).trans
    (sheetValue_beside r T e.toSplitPlace a b))).symm

end TraceBasis
end Annulus.ParallelCores

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

open scoped Matrix Classical
namespace Annulus.ParallelCores

section
open Skein.Lee Skein.Lee.Complexes Skein.Lee.Complexes.Matching Skein.Lee.Tangle
  Skein.Lee.Tangle.Boundary Skein.Lee.BasedTangle Skein.Lee.Diagram
  OAI.CategoryTheory.BigradedDG.Morita.ConeBound
open Skein.TangleMovie Skein.TangleMovie.Foam
open Skein.SignedDisk OAI.Algebra.BigradedComplex OAI.CategoryTheory.TwistedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open Skein.SignedDisk.WebSector Skein.SignedDisk.WebSector.DotSite

variable {a b : BoundaryDegree} {x : Web a b} {ℓ : WebSector.Matching a b} {V : Type} [Fintype V]
    (w : Components x.diagram ℓ.arc V) (r : Base)

lemma project_include (p : Colors V) :
    projection w r p ⊚₀ DotSite.inclusion w r p = CategoryTheory.TwistedComplex.unit _ _ := by
  rw [projection, DotSite.inclusion, matrixClass_mul]
  refine matrixClass_congr r _ ℓ.web.one_inDegree ?_ ?_
  · rw [ThroughMatching.degree_complement, neg_add_cancel]
  · exact (ThroughMatching.loopMatrix_orthogonal ℓ.pairingEquiv w p p).trans (ite_eq_left rfl)

private lemma include_graded (p : Colors V) :
    Morita.Homogeneous (qDegree (degree p)) (homologyEquiv (DotSite.inclusion w r p)) :=
  gr_homologyEquiv (loc_ofMatrix _)

private lemma project_graded (p : Colors V) :
    Morita.Homogeneous (-qDegree (degree p)) (homologyEquiv (projection w r p)) := by
  have eq : -qDegree (degree p) = qDegree (degree (ThroughMatching.complement p)) := by
    rw [ThroughMatching.degree_complement, qDegree, qDegree]
    exact Prod.ext (neg_zero) rfl
  rw [eq]
  exact gr_homologyEquiv (loc_ofMatrix _)

variable {W : Type} [AddCommGroup W] [Module ℂ W]
    {f : (webModel a b).complexes r → W}

include w in
lemma trace_split (pocket : CyclicTrace f) :
    f (webObject x r) =
      (2 ^ Nat.card V : ℂ) • f (webObject ℓ.web r) := by
  rw [← pocket.one, webObject, ← homologyEquiv_e, ← layers w r, map_sum, map_sum]
  have shot (p : Colors V) :=
    pocket.cycle (include_graded w r p) (project_graded w r p)
  have sign (q : ℤ) : Algebra.BigradedComplex.sign ℂ (qDegree q) = 1 := sign_zero
  have fee (p : Colors V) :
      pocket.trace _ (homologyEquiv (DotSite.inclusion w r p ⊚₀ projection w r p)) = f (webObject ℓ.web r) := by
    rw [homologyEquiv_mul, shot, sign, one_smul, ← homologyEquiv_mul, project_include,
        homologyEquiv_e, pocket.one]
  simp_rw [fee]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  congr 1
  simp [Colors, Nat.card_eq_fintype_card]

end

open Skein Skein.TangleCategory Skein.SignedDisk Skein.EnhancedSewing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

namespace TraceBasis

variable {R : PhasedCategories} {K : BallOperations} {T : TangleOperations}
variable {V : TangleAction K T webSectors.zero.toSector} {r : FilmEvaluation K R}

def webCalculus (s : TraceBasis webSectors V r) (pocket : s.HasTraces)
    (d : GeneratorsDetermineMaps V) : WebCalculus words (threadObj R) where
  concentration := s.concentration
  webClass p q x := s.close p q (ResolutionCube.webObject .special x)
  graded p q _ := s.graded p q _
  independent p q := by
    apply (linearIndependent_equiv (WebSector.Matching.matching p.boundaryList
          q.boundaryList).symm).mp
    exact s.independent p q
  span p q u hu := by
    apply Submodule.span_mono _ (s.span p q u hu)
    rintro _ ⟨x, rfl⟩
    exact ⟨(WebSector.Matching.matching p.boundaryList q.boundaryList).symm x, rfl⟩
  split p q x := by
    obtain ⟨C, hC, ⟨w⟩⟩ := x.hasUnderlyingMatching
    let := Fintype.ofFinite C
    exact ⟨C, hC, ⟨w⟩, trace_split w .special (f := s.close p q) (pocket p q)⟩
  empty p := s.unit p
  stack p q t x y :=
    ((s.add p t).iso (CategoryTheory.TwistedComplex.componentIso₂ (ResolutionCube.stackBase .special) x y).iso).trans
      (s.stack d p q t (ResolutionCube.webObject .special x) (ResolutionCube.webObject .special y))

def annularWebCalculus (s : TraceBasis webSectors V r) (pocket : s.HasTraces)
    (d : GeneratorsDetermineMaps V) : AnnularWebCalculus V r where
  toTraceBasis := s
  webCalculus := s.webCalculus pocket d
  evalWeb _ _ _ := rfl
  side e p p' q q' x y := by
    have h :=
      s.beside d e p p' q q' (ResolutionCube.webObject .special x)
        (ResolutionCube.webObject .special y)
    rw [ResolutionCube.reduced_juxtaposition_eq_sideFunctor] at h
    exact (((s.add _ _).iso (CategoryTheory.TwistedComplex.componentIso₂
      (ResolutionCube.sideBase (ResolutionCube.sum_keys V.juxtaposition e p q) (ResolutionCube.sum_keys V.juxtaposition e p' q') .special)
      x y).iso).trans h).symm

end TraceBasis
end Annulus.ParallelCores

end

end OAI.Geometry.ExoticSphere
