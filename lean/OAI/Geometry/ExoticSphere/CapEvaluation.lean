import OAI.Geometry.ExoticSphere.SectorGrading
import OAI.Geometry.ExoticSphere.SphereHomology

/-!
On the homotopy sphere, an ambient chart encloses the wall of the marked tube. Projecting its label
to the compensating degree recovers the degree-zero part of the closed class.
-/

/-! ## The closed map applied to both classes on this presentation -/

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
open Skein Skein.SeparatingCut ParallelCore Skein.Sector
noncomputable section
namespace CapEvaluation
section
variable {S : Ambient} (T : FramedTube S.X) (J : Band)
    (a : Meridian.closedRegion T Tube.tubeRadius ⊆ S.gap J.lo J.hi)

abbrev CapModule := (Meridian.tubeRegion T Tube.tubeRadius Tube.tubeRadius_lt_one).PhasedModule

/-- `LasagnaModule.ModuleOf` is the parametrized ordinary **whole-X** module. -/
def close : CapModule (S := S) T →ₗ[ℂ] LasagnaModule.ModuleOf S.orientation S.ballData :=
  (SectorClosure.CapBoundary.close J).comp (Meridian.insertIntoSlab (h := Tube.tubeRadius_lt_one) J
      a)

abbrev emptyClass : CapModule (S := S) T :=
  (SectorClosure.emptyProfile.closure (S := S) T Tube.tubeRadius_lt_one).cls

abbrev pairedClass : CapModule (S := S) T :=
  (SectorClosure.pairedProfile.closure (S := S) T Tube.tubeRadius_lt_one).cls

end

open ExoticSphere

end CapEvaluation

end

end OAI.Geometry.ExoticSphere

/-!
## Realizing simultaneous `ClosedEvaluation.PairEnclosure` comparisons

Use this geometry on the candidate already proved to be a homotopy sphere.
-/

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Topology _root_.Manifold Function Real unitInterval
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
open Skein Skein.SeparatingCut ParallelCore Skein.Sector
open Skein.CoreLoop
noncomputable section
namespace CapEvaluation

def angle (x : I) := Circle.exp (-π + x.val * (2*π))

private lemma continuous_angle : Continuous angle := by unfold angle; fun_prop

private lemma angle_one : angle 1 = angle 0 := Circle.exp_eq_exp.mpr ⟨1, by simp⟩

private lemma angle_surjective : Surjective angle := by
  intro x; obtain ⟨t, h, v⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ x)
  have g := Real.pi_pos
  let k := (t+π)/(2*π)
  have i : k*(2*π) = t+π := div_mul_cancel₀ _ (by positivity)
  have e : k ∈ (I : Set ℝ) := by
    constructor
    · apply div_nonneg <;> linarith [h.1, h.2]
    apply (div_le_one _).mpr <;> linarith [h.2]
  use ⟨k, e⟩
  exact (congrArg Circle.exp (show -π + k*(2*π) = t by rw [i]; ring)).trans v

private lemma eq_endpoints_of_angle_eq {x y : I} (w : x.val < y.val) (p : angle x = angle y) :
    x = 0 ∧ y = 1 := by
  have g := Real.pi_pos
  obtain ⟨k, h⟩ := Circle.exp_eq_exp.mp p.symm
  have l : x.val + k = y.val := mul_right_cancel₀ (by positivity : 2*π ≠ 0) (by linarith)
  have i : (1 : ℝ) ≤ k := by
    exact_mod_cast (show (1 : ℤ) ≤ k from Int.add_one_le_of_lt (by exact_mod_cast (show (0 : ℝ) < k by linarith)))
  refine ⟨Subtype.ext (show x.val = 0 by linarith [x.prop.1, y.prop.2]),
    Subtype.ext (show y.val=1 by linarith [x.prop.1,y.prop.2])⟩

lemma nullhomotopic_loop {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    (f : Circle → Y) (p : Continuous f) : Manifold.EmbeddedLoop.ContractsTo f (f (angle 0)) := by
  let t := f (angle 0)
  let g : Path t t := ⟨⟨f ∘ angle, p.comp continuous_angle⟩, rfl, congrArg f angle_one⟩
  obtain ⟨L⟩ := SimplyConnectedSpace.paths_homotopic g (Path.refl t)
  let u : C(I × I, I × Circle) := ⟨Prod.map id angle, continuous_id.prodMap continuous_angle⟩
  have k : IsQuotientMap u :=
    u.continuous.isClosedMap.isQuotientMap u.continuous (surjective_id.prodMap angle_surjective)
  have end_eq (b x y : I) (h : x.val < y.val) (p : angle x = angle y) : L (b, x) = L (b, y) := by
    rw [(eq_endpoints_of_angle_eq h p).1, (eq_endpoints_of_angle_eq h p).2, L.source, L.target]
  let a : C(I×I, Y) := L.toHomotopy.toContinuousMap
  have e : Function.FactorsThrough a u := by
    rintro ⟨x, y⟩ ⟨z, w⟩ h; change (x, angle y) = (z, angle w) at h
    obtain ⟨rfl, L'⟩ := Prod.mk.inj h
    rcases lt_trichotomy y.val w.val with p|d|p
    · exact end_eq x y w p L'
    · rw [Subtype.ext d]
    exact (end_eq x w y p L'.symm).symm
  let T := k.lift a e
  have j (s r : I) : T (s, angle r) = L (s, r) := DFunLike.congr_fun (k.lift_comp a e) (s, r)
  use T, T.continuous; constructor <;> intro t <;> obtain ⟨z, rfl⟩ := angle_surjective t
  · exact (j 0 z).trans (by simp [g])
  exact (j 1 z).trans (by simp [t])

open Skein.BallSplitting Manifold.EmbeddedLoop SectorClosure SectorClosure.Degree
variable {S : Ambient} (T : FramedTube S.X) [SimplyConnectedSpace S.X]

/-- Wall containing the sets of sectors which enter the `Simple`-comparison on either side of
one of the two angular cuts. -/
abbrev sectorWall := sectorAroundPi.closedSector T Tube.tubeRadius

lemma exists_enclosing_chart :
    ∃ t : RadialChart S (ClosedEvaluation.fullSlice S).piece, sectorWall T ⊆ t.chart.target := by
  have m : π ∈ sectorAroundPi.extent := ⟨by change π-1 ≤ _; linarith, by change _ ≤ π+1; linarith⟩
  let k : Circle → S.X := TubeEnclosure.coreLoop T sectorAroundPi π
  have h : (0:ℝ) ≤ Tube.tubeRadius := by norm_num [Tube.tubeRadius]
  have v := TubeEnclosure.isEmbeddingLoop_core T h Tube.tubeRadius_lt_one sectorAroundPi π m
  have L : IsEmbeddingLoop AmbientSpace k := v
  obtain ⟨f, a, b⟩ :=
    TubeEnclosure.coveredByChart_of_core T h Tube.tubeRadius_lt_one sectorAroundPi π m
    (ChartEnclosure.coveredByChart_of_contractsTo (f := k) L (nullhomotopic_loop k L.smooth.continuous) (by simp [AmbientSpace, Euclidean]))
  obtain ⟨d, x⟩ := exists_negative_det AmbientSpace
  obtain ⟨c, p, v, j⟩ := S.orientation.exists_positive_chart f.symm a d x
  use { chart := c.symm, source_eq := v.trans a, target_subset := ClosedEvaluation.full_free.symm ▸ subset_univ _,
        preserves_orientation := S.orientation.preservesOrientation_symm j }
  exact b.trans p.ge

abbrev EvaluationBall (J : Band) (w : Meridian.closedRegion T Tube.tubeRadius ⊆ S.gap J.lo J.hi)
    (P : Meridian.PhasedBoundaryLink Tube.tubeRadius) :=
  ClosedEvaluation.PairEnclosure (h := Tube.tubeRadius_lt_one) P semicircle J w (sectorWall T)

lemma exists_evaluationBall (J : Band) (w : Meridian.closedRegion T Tube.tubeRadius ⊆
      S.gap J.lo J.hi) (P : Meridian.PhasedBoundaryLink Tube.tubeRadius) :
    Nonempty (EvaluationBall T J w P) := by
  obtain ⟨t, v⟩ := exists_enclosing_chart T
  apply ClosedEvaluation.PairEnclosure.exists_pairEnclosure semicircle P J w (sectorWall T) _ t v
  exact ClosedEvaluation.containsBothSegments_of_lt (S := S) (h := Tube.tubeRadius_lt_one) (T := T) semicircle sectorAroundPi (by rw [semicircle_endpoints.2]; change π-1 < _; linarith) (by rw [semicircle_endpoints.2]; change _ < π+1; linarith)

end CapEvaluation

end

end OAI.Geometry.ExoticSphere

/-! ## Cut down to a single group, not the total label space -/

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Topology _root_.Manifold Function Real unitInterval DirectSum
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
open Skein Skein.SeparatingCut ParallelCore Skein.Sector
open Skein.CoreLoop Skein.EulerShift
noncomputable section
namespace CapEvaluation

open Skein.DiskReading (Fiber includeLabel)

variable {S : Ambient} {T : FramedTube S.X} {J : Band}
    {w : Meridian.closedRegion T Tube.tubeRadius ⊆ S.gap J.lo J.hi}
      {P : Meridian.PhasedBoundaryLink Tube.tubeRadius}
    (B : EvaluationBall T J w P) (e : HasEulerShift S.ballData)

namespace DegreeZero
open Skein.CoreLoop.ClosedEvaluation Skein.CoreLoop.ClosedEvaluation.PairEnclosure
  Skein.Sector.Region Skein.Sector.Meridian.Transport Skein.Sector.Meridian.Transport.Bidegree

abbrev boundaryLink := B.toEnclosure.link

lemma inputs_empty :
    (background (S := S) (T := T) (h := Tube.tubeRadius_lt_one) P J w).slots=[] := by
  rw [background, extendToAmbient_slots]; rfl

abbrev fill (j : Skein.Bidegree) (x : S.ballData.Label (boundaryLink B) j) :
    Region.Filling (ClosedEvaluation.fullSlice S).piece :=
  (B.toEnclosure.cuts_background inputs_empty).exterior.attachLabel j x

abbrev grading (e : HasEulerShift S.ballData) := Retiming.eulerGrading (S := S) e

def exteriorShift :=
  -Topology.AlexanderSpanier.χ ((ClosedEvaluation.fullSlice S).representative
      (fill B 0 0)).exteriorSurface

lemma degree_fill (j) (x : S.ballData.Label (boundaryLink B) j) :
    (grading e).deg ((ClosedEvaluation.fullSlice S).representative (fill B j x)) =
      j+(0, DegreeZero.exteriorShift B) := by
  have h :
      ((fullSlice S).representative (fill B 0 0)).exteriorSurface =
        ((fullSlice S).representative (fill B j x)).exteriorSurface := by
    unfold RelativeFilling.exteriorSurface exteriorSupport exterior
    have h (j x) :
        ((fullSlice S).representative (fill B j x)).slots=[Slot.mk B.ball B.link j x] := rfl
    rw [h 0, h j, holes_cons, holes_cons]; rfl
  change (grading e).scale (j+0)+(0, -Topology.AlexanderSpanier.χ _) = _
  rw [add_zero, show (grading e).scale j = j from Prod.ext rfl (one_mul _),
      DegreeZero.exteriorShift, h]

lemma degree_of_insertion (j) (x : S.ballData.Label (boundaryLink B) j) :
    ClosedEvaluation.PairEnclosure.evaluationMap B (includeLabel S.ballData (boundaryLink B) j x) ∈
      (grading e).ordinaryGrading.component (j+(0, DegreeZero.exteriorShift B)) := by
  apply (grading e).ordinaryGrading_mem.mpr
  change ordinaryEquiv S (ClosedEvaluation.toLasagnaModule S
      ((B.toEnclosure.cuts_background inputs_empty).exterior.mapFiber
        (includeLabel S.ballData (boundaryLink B) j x))) ∈ _
  rw [BallSplitting.Substitution.BallExterior.mapFiber_apply, toLasagnaModule_class]
  exact degree_fill B e j x ▸ (grading e).cls_mem _

abbrev requiredDegree : Bidegree := -(0, DegreeZero.exteriorShift B)

abbrev Label := S.ballData.Label (boundaryLink B) (requiredDegree B)

def insert : Label B →ₗ[ℂ] LasagnaModule.ModuleOf S.orientation S.ballData :=
  (ClosedEvaluation.PairEnclosure.evaluationMap B).comp (includeLabel S.ballData (boundaryLink B)
      (requiredDegree B))

include e in
lemma degree_insert (x) : insert B x ∈ (grading e).ordinaryGrading.component 0 :=
  neg_add_cancel (G := Skein.Bidegree) _ ▸ degree_of_insertion B e _ x

abbrev projectLabel : Fiber S.ballData (boundaryLink B) →ₗ[ℂ] Label B :=
  DirectSum.component ℂ Skein.Bidegree (S.ballData.Label (boundaryLink B)) (requiredDegree B)

lemma project_insertion :
    ((grading e).ordinaryGrading.proj 0).comp (ClosedEvaluation.PairEnclosure.evaluationMap B) =
    (insert B).comp (projectLabel B) := by
  ext j x : 2
  rcases eq_or_ne j (requiredDegree B) with g|g
  · subst j
    simp only [LinearMap.comp_apply, projectLabel, DirectSum.component.lof_self]
    exact (grading e).ordinaryGrading.mem_component.mp (degree_insert B e x)
  simp only [LinearMap.comp_apply, projectLabel, DirectSum.component.of, dite_eq_right g, map_zero]
  exact (grading e).ordinaryGrading.proj_eq_zero_of_ne (show 0 ≠
      j+(0, DegreeZero.exteriorShift B) from fun v => g (eq_neg_of_add_eq_zero_left v.symm))
    (degree_of_insertion B e j x)

end DegreeZero

open Skein.Sector.Meridian Skein.Sector.Region Skein.Sector.Meridian.Transport
  Skein.Sector.Meridian.Transport.Bidegree
open SectorClosure (semicircle)

variable (T) (P : Meridian.PhasedBoundaryLink Tube.tubeRadius)

abbrev SectorModule (z : Arc) := (z.phasedSector T Tube.tubeRadius_lt_one P P).PhasedModule

abbrev SectorDrawing (z : Arc) := Region.PhasedFilling (z.phasedSector T Tube.tubeRadius_lt_one P P)

def composeSectors :
    CapEvaluation.SectorModule T P semicircle.complement →ₗ[ℂ] CapEvaluation.SectorModule T P
      semicircle →ₗ[ℂ] CapModule T :=
  (semicircle.completes_complement.phasedGluing T Tube.tubeRadius_lt_one P P).sew

variable {P} (J) (w : Meridian.closedRegion T Tube.tubeRadius ⊆ S.gap J.lo J.hi)
    (F : SectorDrawing T P semicircle.complement) (G : SectorDrawing T P semicircle)

def totalDegree : Bidegree := bidegree F.underlying + bidegree G.underlying

lemma degree_composition :
    close T J w (composeSectors T P F.cls G.cls) ∈ (DegreeZero.grading e).ordinaryGrading.component
      (totalDegree T F G) :=
  SectorClosure.Degree.closure_degree semicircle (e := e) J w P F G

namespace DegreeZero
open Skein.CoreLoop.ClosedEvaluation Skein.CoreLoop.ClosedEvaluation.PairEnclosure
  Skein.CoreLoop.ClosedEvaluation.PairEnclosure.LocalizedPair
variable {T J w} (B : EvaluationBall T J w P) (i : LocalizedPair (T := T) (K := sectorWall T) F G)

def evaluate : Label B := projectLabel B (innerEvaluation F G B i)

private lemma evaluation_eq_closure :
    ClosedEvaluation.PairEnclosure.evaluationMap B (innerEvaluation F G B i) =
      close T J w (composeSectors T P F.cls G.cls) := by
  unfold close composeSectors
  rw [Gluing.sew_cls]; exact evaluationMap_eq_paste F G B i

lemma project_evaluation : insert B (evaluate F G B i) =
    (grading e).ordinaryGrading.proj 0 (close T J w (composeSectors T P F.cls G.cls)) :=
  (evaluation_eq_closure F G B i) ▸ LinearMap.congr_fun (project_insertion B e).symm _

include e in
lemma evaluate_eq_closure (x : totalDegree T F G = 0) :
    insert B (evaluate F G B i) = close T J w (composeSectors T P F.cls G.cls) :=
  (project_evaluation e F G B i).trans ((grading e).ordinaryGrading.mem_component.mp
      (x ▸ degree_composition T J e w F G))

end DegreeZero

end CapEvaluation

end

end OAI.Geometry.ExoticSphere
