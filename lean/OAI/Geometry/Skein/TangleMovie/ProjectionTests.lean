import OAI.Geometry.Skein.TangleMovie.MultijetTransversality

/-!
Multijet tests distinguish cusps, tangencies and triple points and exclude degenerate or
simultaneous events.
-/

/-! ## Disjoint solutions with the same first coordinate -/

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

open Module
namespace JetTest

variable {k l:ℕ} {J N M H:Type}
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {W:FramedSurface} (A:PerturbationRegion) (C:Set (GenericProjection.SurfaceChart W))
  (r : JetTest k TransversePlane (ℝ×J) M) (s : JetTest l TransversePlane (ℝ×N) H)

def valuesAt {R:Type*} (t:ℝ) (d:SpaceTime→R) : Set R :=
  {z| ∃ (c:Fin k→GenericProjection.SurfaceChart W) (w:J),
    ValidPoints A C (r.points (t,w)) c ∧
    r.eval planeProjection c (t,w)=0 ∧ ∀i,d ((c i).parametrization (r.points (t,w) i))=z}

def fixTime (t:ℝ) : JetTest k TransversePlane J M where
  points w:=r.points (t,w)
  condition w:=r.condition (t,w)

def simultaneous : JetTest (k+l) TransversePlane (ℝ×J×N) (M×H) where
  points w:= Fin.append (r.points (w.1,w.2.1)) (s.points (w.1,w.2.2))
  condition w y:= (r.condition (w.1,w.2.1) (y ∘ Fin.castAdd l),s.condition (w.1,w.2.2) (y ∘ Fin.natAdd k))

variable {r s}

protected lemma Regular.fixTime (h:r.Regular) (t:ℝ) : (r.fixTime t).Regular where
  arity_le := h.arity_le
  smooth_points i:= (h.smooth_points i).comp (contDiff_const.prodMk contDiff_id)
  smooth_condition := h.smooth_condition.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  lifts_lines w := h.lifts_lines (t,w)

protected lemma Regular.simultaneous (u:r.Regular) (v:s.Regular)
    (h:k+l≤6) : (r.simultaneous s).Regular where
  arity_le:=h
  smooth_points := by
    intro i
    refine Fin.addCases (motive:=fun i=>ContDiff ℝ ∞ (fun w=>(r.simultaneous s).points w i)) ?_ ?_ i
    · intro i
      simp [simultaneous]
      exact (u.smooth_points i).comp (contDiff_fst.prodMk contDiff_snd.fst)
    intro i
    simp [simultaneous]
    exact (v.smooth_points i).comp (contDiff_fst.prodMk contDiff_snd.snd)
  smooth_condition := by
    apply ContDiff.prodMk
    · exact u.smooth_condition.comp ((contDiff_fst.fst.prodMk contDiff_fst.snd.fst).prodMk
        (contDiff_pi.mpr fun _=>contDiff_apply .. |>.comp contDiff_snd))
    exact v.smooth_condition.comp ((contDiff_fst.fst.prodMk contDiff_fst.snd.snd).prodMk
        (contDiff_pi.mpr fun _=>contDiff_apply .. |>.comp contDiff_snd))
  lifts_lines w m := by
    obtain ⟨x,i⟩:=u.lifts_lines (w.1,w.2.1) m.1
    obtain ⟨y,j⟩:=v.lifts_lines (w.1,w.2.2) m.2

    refine ⟨Fin.append x y,fun a b=>?_⟩
    simpa [simultaneous,comp_def,Prod.ext_iff,Pi.add_def,Pi.smul_def]
      using And.intro (i a (b ∘ Fin.castAdd l)) (j a (b ∘ Fin.natAdd k))

lemma ValidPoints.append {x:Fin k→TransversePlane} {c} {y:Fin l→TransversePlane} {d}
    (h:ValidPoints A C x c) (n:ValidPoints A C y d)
    (e:∀ i j,(c i).parametrization (x i)≠(d j).parametrization (y j)):
    ValidPoints A C (Fin.append x y) (Fin.append c d) := by
  constructor
  · refine Fin.addCases ?_ ?_
    · simpa using h.1
    simpa using n.1
  refine fun {i j}=>?_
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp
  · exact fun u=>h.2 u
  · exact fun u=>(e _ _ u).elim
  · exact fun u=>(e _ _ u.symm).elim
  exact fun u=>n.2 u

variable [FiniteDimensional ℝ J] [FiniteDimensional ℝ N]
  [FiniteDimensional ℝ M] [FiniteDimensional ℝ H] {A} {C}

lemma Regular.generic_empty (u:r.Regular) (g:finrank ℝ J + 1 ≤ finrank ℝ M)
    {R:Type} (t:ℝ) (d:SpaceTime→R) :
    AlmostEveryPerturbation A planeProjection C (fun _ D=> r.valuesAt A D t d = ∅) :=
  AlmostEveryPerturbation.mono ((u.fixTime t).generic_avoidance g) fun _ _ y=>Set.eq_empty_iff_forall_notMem.mpr (by
    rintro _ ⟨c,w,h,m,_⟩;exact y c w h m)

lemma Regular.generic_separation (u:r.Regular) (g:finrank ℝ J + 1 ≤ finrank ℝ M)
    (v:s.Regular) (q:finrank ℝ N + 1 ≤ finrank ℝ H)
    (h:k+l≤6) {R:Type} (d:SpaceTime→R) :
    AlmostEveryPerturbation A planeProjection C (fun _ D=>∀t,∀ z∈r.valuesAt A D t d,
      ∀ w∈s.valuesAt A D t d,z=w) :=
  AlmostEveryPerturbation.mono ((u.simultaneous v h).generic_avoidance (by rw [finrank_prod,finrank_prod,finrank_prod,finrank_self];omega)) fun _ D y=>by
       rintro t a ⟨c,w,m,i,si⟩ b ⟨f,z,n,j,sj⟩
       by_contra e
       apply y (Fin.append c f) (t,w,z) (m.append A D n
         (fun i j k=>e ((si i).symm.trans ((congrArg d k).trans (sj j)))))
       simpa [eval,simultaneous,comp_def,Prod.ext_iff] using And.intro i j

end JetTest

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

open Module
namespace Multijet

def cuspTest : JetTest 1 TransversePlane (ℝ×ℝ) TransversePlane where

  points w:= ![(w.1,w.2)]
  condition _ f:=((f 0).2.2.1)

lemma cuspTest_regular : cuspTest.Regular := by
  refine ⟨by decide,fun i=>?_,?_,fun w d=>⟨![(0,0,d,0,0)],fun _ _=>?_⟩⟩
  · fin_cases i; simp [cuspTest]; fun_prop
  · dsimp [cuspTest,uncurry];fun_prop
  ext <;> simp [cuspTest,Pi.add_def,Pi.smul_def]

def tangencyTest : JetTest 2 TransversePlane (ℝ×ℝ×ℝ×ℝ) (TransversePlane×TransversePlane) where

  points w:= ![(w.1,w.2.1),(w.1,w.2.2.1)]
  condition w f:=((f 0).1 - (f 1).1,(f 0).2.2.1 - w.2.2.2 • (f 1).2.2.1)

lemma tangencyTest_regular : tangencyTest.Regular := by
  refine ⟨by decide,fun i=>?_,?_,fun w d=>⟨![(d.1,0,d.2,0,0),0],fun _ _=>?_⟩⟩
  · fin_cases i <;> simp [tangencyTest] <;> fun_prop
  · dsimp [tangencyTest,uncurry];fun_prop
  ext <;> simp [tangencyTest,Pi.add_def,Pi.smul_def] <;> ring

def tripleTest : JetTest 3 TransversePlane (ℝ×ℝ×ℝ×ℝ) (TransversePlane×TransversePlane) where

  points w:= ![(w.1,w.2.1),(w.1,w.2.2.1),(w.1,w.2.2.2)]
  condition _ f:=((f 0).1 - (f 1).1,(f 0).1 - (f 2).1)

lemma tripleTest_regular : tripleTest.Regular := by
  refine ⟨by decide,fun i=>?_,?_,fun w d=>⟨![0,(-d.1,0,0,0,0),(-d.2,0,0,0,0)],fun _ _=>?_⟩⟩
  · fin_cases i <;> simp [tripleTest] <;> fun_prop
  · dsimp [tripleTest,uncurry];fun_prop
  ext <;> simp [tripleTest,Pi.add_def,Pi.smul_def] <;> ring

def degenerateFoldTest : JetTest 1 TransversePlane (ℝ×ℝ) (ℝ×ℝ) where

  points w:= ![(w.1,w.2)]
  condition _ f:=((f 0).2.2.1.1,(f 0).2.2.2.1.1)

lemma degenerateFoldTest_regular : degenerateFoldTest.Regular := by
  refine ⟨by decide,fun i=>?_,?_,fun w d=>⟨![(0,0,(d.1,0),(d.2,0),0)],fun _ _=>?_⟩⟩
  · fin_cases i; simp [degenerateFoldTest]; fun_prop
  · dsimp [degenerateFoldTest,uncurry];fun_prop
  ext <;> simp [degenerateFoldTest,Pi.add_def,Pi.smul_def]

local notation "S" => projectedEvent

abbrev eventLocus (A:PerturbationRegion) {W:FramedSurface} (C:Set (GenericProjection.SurfaceChart W)) (t:ℝ) : Set Space :=
  cuspTest.valuesAt A C t S ∪ tangencyTest.valuesAt A C t S ∪ tripleTest.valuesAt A C t S

structure TransverseEvents (A:PerturbationRegion) {W:FramedSurface} (C:Set (GenericProjection.SurfaceChart W)) : Prop where
  cusp : cuspTest.Transverse A planeProjection C
  tangency : tangencyTest.Transverse A planeProjection C
  triple : tripleTest.Transverse A planeProjection C
  unique_event (t:ℝ) : (eventLocus A C t).Subsingleton
  unique_degenerateFold (t:ℝ) : (degenerateFoldTest.valuesAt A C t id).Subsingleton

lemma generic_no_event {A:PerturbationRegion} {W:FramedSurface} {C:Set (GenericProjection.SurfaceChart W)} (t:ℝ) :
    AlmostEveryPerturbation A planeProjection C (fun _ D=> eventLocus A D t=∅ ∧ degenerateFoldTest.valuesAt A D t id = ∅) :=
  ((cuspTest_regular.generic_empty (by simp [TransversePlane,finrank_prod]) t S).and
   (((tangencyTest_regular.generic_empty (by simp [TransversePlane,finrank_prod]) t S).and
    (tripleTest_regular.generic_empty (by simp [TransversePlane,finrank_prod]) t S)).and
     (degenerateFoldTest_regular.generic_empty (by simp [finrank_prod]) t (id:SpaceTime→SpaceTime)))).mono
       fun _ _ h=>by
         refine ⟨?_,h.2.2⟩
         simp [eventLocus,h.1,h.2.1.1,h.2.1.2]

local macro "check_d" : term => `(by simp [TransversePlane, finrank_prod])

lemma generic_transversality {A:PerturbationRegion} {W:FramedSurface} {C:Set (GenericProjection.SurfaceChart W)} :
    AlmostEveryPerturbation A planeProjection C (fun _ D=>TransverseEvents A D) := by
  apply AlmostEveryPerturbation.mono
    ((((cuspTest_regular.generic_separation check_d cuspTest_regular check_d (by decide) S).and
        ((cuspTest_regular.generic_separation check_d tangencyTest_regular check_d (by decide) S).and
         (cuspTest_regular.generic_separation check_d tripleTest_regular check_d (by decide) S))).and
       (((tangencyTest_regular.generic_separation check_d tangencyTest_regular check_d (by decide) S).and
          (tangencyTest_regular.generic_separation check_d tripleTest_regular check_d (by decide) S)).and
         ((tripleTest_regular.generic_separation check_d tripleTest_regular check_d (by decide) S).and
           (degenerateFoldTest_regular.generic_separation check_d degenerateFoldTest_regular check_d (by decide) (id:SpaceTime→SpaceTime))))).and
      ((cuspTest_regular.generic_transverse check_d).and ((tangencyTest_regular.generic_transverse check_d).and (tripleTest_regular.generic_transverse check_d))))
  intro U D
  rintro ⟨⟨⟨a,b,c⟩,⟨x,y⟩,m,n⟩,f,g,h⟩
  refine ⟨f,g,h,fun t=>?_,fun t _ p _ q=>n t _ p _ q⟩
  intro _ p _ q
  rcases p with (p|p)|p <;> rcases q with (q|q)|q
  exacts [
    a t _ p _ q,b t _ p _ q,c t _ p _ q,
    (b t _ q _ p).symm,x t _ p _ q,y t _ p _ q,
    (c t _ q _ p).symm,(y t _ q _ p).symm,m t _ p _ q]

end Multijet

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

open Module
namespace Multijet

section

def degenerateCuspTest : JetTest 1 TransversePlane (ℝ×ℝ×ℝ) (TransversePlane×TransversePlane) where

  points w:= ![(w.1,w.2.1)]
  condition w f:=((f 0).2.2.1,(f 0).2.2.2.2 - w.2.2 • (f 0).2.2.2.1)

lemma degenerateCuspTest_regular : degenerateCuspTest.Regular := by
  refine ⟨by decide,fun i=>?_,?_,fun w d=>⟨![(0,0,d.1,0,d.2)],fun _ _=>?_⟩⟩
  · fin_cases i; simp [degenerateCuspTest]; fun_prop
  · dsimp [degenerateCuspTest,uncurry];fun_prop
  ext <;> simp [degenerateCuspTest,Pi.add_def,Pi.smul_def] <;> ring

def cuspCrossingTest : JetTest 2 TransversePlane (ℝ×ℝ×ℝ) (TransversePlane×TransversePlane) where

  points w:= ![(w.1,w.2.1),(w.1,w.2.2)]
  condition _ f:=((f 0).1 - (f 1).1,(f 0).2.2.1)

lemma cuspCrossingTest_regular : cuspCrossingTest.Regular := by
  refine ⟨by decide,fun i=>?_,?_,fun w d=>⟨![(d.1,0,d.2,0,0),0],fun _ _=>?_⟩⟩
  · fin_cases i <;> simp [cuspCrossingTest] <;> fun_prop
  · dsimp [cuspCrossingTest,uncurry];fun_prop
  ext <;> simp [cuspCrossingTest,Pi.add_def,Pi.smul_def] <;> ring

def tangentTripleTest : JetTest 3 TransversePlane (ℝ×ℝ×ℝ×ℝ×ℝ) (TransversePlane×TransversePlane×TransversePlane) where

  points w:= ![(w.1,w.2.1),(w.1,w.2.2.1),(w.1,w.2.2.2.1)]
  condition w f:=((f 0).1 - (f 1).1,(f 0).1 - (f 2).1,(f 0).2.2.1 - w.2.2.2.2 • (f 1).2.2.1)

lemma tangentTripleTest_regular : tangentTripleTest.Regular := by
  refine ⟨by decide,fun i=>?_,?_,fun w d=>⟨![(0,0,d.2.2,0,0),(-d.1,0,0,0,0),(-d.2.1,0,0,0,0)],fun _ _=>?_⟩⟩
  · fin_cases i <;> simp [tangentTripleTest] <;> fun_prop
  · dsimp [tangentTripleTest,uncurry];fun_prop
  ext <;> simp [tangentTripleTest,Pi.add_def,Pi.smul_def] <;> ring

def quadrupleTest : JetTest 4 TransversePlane (ℝ×ℝ×ℝ×ℝ×ℝ) (TransversePlane×TransversePlane×TransversePlane) where

  points w:= ![(w.1,w.2.1),(w.1,w.2.2.1),(w.1,w.2.2.2.1),(w.1,w.2.2.2.2)]
  condition _ f:=((f 0).1 - (f 1).1,(f 0).1 - (f 2).1,(f 0).1 - (f 3).1)

lemma quadrupleTest_regular : quadrupleTest.Regular := by
  refine ⟨by decide,fun i=>?_,?_,fun w d=>⟨![0,(-d.1,0,0,0,0),(-d.2.1,0,0,0,0),(-d.2.2,0,0,0,0)],fun _ _=>?_⟩⟩
  · fin_cases i <;> simp [quadrupleTest] <;> fun_prop
  · dsimp [quadrupleTest,uncurry];fun_prop
  ext <;> simp [quadrupleTest,Pi.add_def,Pi.smul_def] <;> ring
end

section

def foldPairTest (t:ℝ) : JetTest 2 TransversePlane (ℝ×ℝ) (ℝ×ℝ×ℝ) where

  points w:= ![(t,w.1),(t,w.2)]
  condition _ f:=((f 0).1.1 - (f 1).1.1,(f 0).2.2.1.1,(f 1).2.2.1.1)

lemma foldPairTest_regular (t:ℝ) : (foldPairTest t).Regular := by
  refine ⟨by decide,fun i=>?_,?_,fun w d=>⟨![((d.1,0),0,(d.2.1,0),0,0),(0,0,(d.2.2,0),0,0)],fun _ _=>?_⟩⟩
  · fin_cases i <;> simp [foldPairTest] <;> fun_prop
  · dsimp [foldPairTest,uncurry];fun_prop
  ext <;> simp [foldPairTest,Pi.add_def,Pi.smul_def]; ring

def crossingFoldTest (t:ℝ) : JetTest 2 TransversePlane (ℝ×ℝ) (TransversePlane×ℝ) where

  points w:= ![(t,w.1),(t,w.2)]
  condition _ f:=((f 0).1 - (f 1).1,(f 0).2.2.1.1)

lemma crossingFoldTest_regular (t:ℝ) : (crossingFoldTest t).Regular := by
  refine ⟨by decide,fun i=>?_,?_,fun w d=>⟨![(d.1,0,(d.2,0),0,0),0],fun _ _=>?_⟩⟩
  · fin_cases i <;> simp [crossingFoldTest] <;> fun_prop
  · dsimp [crossingFoldTest,uncurry];fun_prop
  ext <;> simp [crossingFoldTest,Pi.add_def,Pi.smul_def] <;> ring

def alignedFoldTest (t:ℝ) : JetTest 3 TransversePlane (ℝ×ℝ×ℝ) (TransversePlane×ℝ×ℝ) where

  points w:= ![(t,w.1),(t,w.2.1),(t,w.2.2)]
  condition _ f:=((f 1).1 - (f 2).1,(f 0).2.2.1.1,(f 0).1.1 - (f 1).1.1)

lemma alignedFoldTest_regular (t:ℝ) : (alignedFoldTest t).Regular := by
  refine ⟨by decide,fun i=>?_,?_,fun w d=>⟨![((d.2.2,0),0,(d.2.1,0),0,0),0,(-d.1,0,0,0,0)],fun _ _=>?_⟩⟩
  · fin_cases i <;> simp [alignedFoldTest] <;> fun_prop
  · dsimp [alignedFoldTest,uncurry];fun_prop
  ext <;> simp [alignedFoldTest,Pi.add_def,Pi.smul_def] <;> ring

def alignedCrossingsTest (t:ℝ) : JetTest 4 TransversePlane (ℝ×ℝ×ℝ×ℝ) (TransversePlane×TransversePlane×ℝ) where

  points w:= ![(t,w.1),(t,w.2.1),(t,w.2.2.1),(t,w.2.2.2)]
  condition _ f:=((f 0).1 - (f 1).1,(f 2).1 - (f 3).1,(f 0).1.1 - (f 2).1.1)

lemma alignedCrossingsTest_regular (t:ℝ) : (alignedCrossingsTest t).Regular := by
  refine ⟨by decide,fun i=>?_,?_,fun w d=>⟨![0,(-d.1,0,0,0,0),((-d.2.2,0),0,0,0,0),((-d.2.2,0)-d.2.1,0,0,0,0)],fun _ _=>?_⟩⟩
  · fin_cases i <;> simp [alignedCrossingsTest] <;> fun_prop
  · dsimp [alignedCrossingsTest,uncurry];fun_prop
  ext <;> simp [alignedCrossingsTest,Pi.add_def,Pi.smul_def] <;> ring
end

section -- Involving a fixed site (possibly Morse).

def stationaryTest (y:TransversePlane) : JetTest 1 TransversePlane ℝ TransversePlane where

  points _:= ![y]
  condition _ f:=((f 0).2.2.1)

lemma stationaryTest_regular (y:TransversePlane) : (stationaryTest y).Regular := by
  refine ⟨by decide,fun i=>?_,?_,fun w d=>⟨![(0,0,d,0,0)],fun _ _=>?_⟩⟩
  · fin_cases i; simp [stationaryTest]; fun_prop
  · dsimp [stationaryTest,uncurry];fun_prop
  ext <;> simp [stationaryTest,Pi.add_def,Pi.smul_def]

def rankDropTest (y:TransversePlane) : JetTest 1 TransversePlane ℝ TransversePlane where

  points _:= ![y]
  condition w f:=((f 0).2.1 - w • (f 0).2.2.1)

lemma rankDropTest_regular (y:TransversePlane) : (rankDropTest y).Regular := by
  refine ⟨by decide,fun i=>?_,?_,fun w d=>⟨![(0,d,0,0,0)],fun _ _=>?_⟩⟩
  · fin_cases i; simp [rankDropTest]; fun_prop
  · dsimp [rankDropTest,uncurry];fun_prop
  ext <;> simp [rankDropTest,Pi.add_def,Pi.smul_def] <;> ring

def doublePointTest (y:TransversePlane) (t:ℝ) : JetTest 2 TransversePlane ℝ TransversePlane where

  points w:= ![y,(t,w)]
  condition _ f:=((f 0).1 - (f 1).1)

lemma doublePointTest_regular (y:TransversePlane) (t:ℝ) : (doublePointTest y t).Regular := by
  refine ⟨by decide,fun i=>?_,?_,fun w d=>⟨![(d,0,0,0,0),0],fun _ _=>?_⟩⟩
  · fin_cases i <;> simp [doublePointTest] <;> fun_prop
  · dsimp [doublePointTest,uncurry];fun_prop
  ext <;> simp [doublePointTest,Pi.add_def,Pi.smul_def] <;> ring

def alignedCrossingTest (y:TransversePlane) (t:ℝ) : JetTest 3 TransversePlane (ℝ×ℝ) (TransversePlane×ℝ) where

  points w:= ![y,(t,w.1),(t,w.2)]
  condition _ f:=((f 1).1 - (f 2).1,(f 0).1.1 - (f 1).1.1)

lemma alignedCrossingTest_regular (y:TransversePlane) (t:ℝ) : (alignedCrossingTest y t).Regular := by
  refine ⟨by decide,fun i=>?_,?_,fun w d=>⟨![((d.2,0),0,0,0,0),0,(-d.1,0,0,0,0)],fun _ _=>?_⟩⟩
  · fin_cases i <;> simp [alignedCrossingTest] <;> fun_prop
  · dsimp [alignedCrossingTest,uncurry];fun_prop
  ext <;> simp [alignedCrossingTest,Pi.add_def,Pi.smul_def] <;> ring
end

structure AvoidsDegeneracies (A:PerturbationRegion) {W:FramedSurface} (C:Set (GenericProjection.SurfaceChart W)) : Prop where
  avoids_degenerateCusp : Multijet.degenerateCuspTest.AvoidsZero A planeProjection C
  avoids_cuspCrossing : Multijet.cuspCrossingTest.AvoidsZero A planeProjection C
  avoids_tangentTriple : Multijet.tangentTripleTest.AvoidsZero A planeProjection C
  avoids_quadruple : Multijet.quadrupleTest.AvoidsZero A planeProjection C
structure RegularTime (A:PerturbationRegion) {W:FramedSurface} (C:Set (GenericProjection.SurfaceChart W)) (t:ℝ) : Prop where
  no_event : eventLocus A C t=∅
  no_degenerateFold : degenerateFoldTest.valuesAt A C t id=∅
  avoids_foldPair : (Multijet.foldPairTest t).AvoidsZero A planeProjection C
  avoids_crossingFold : (Multijet.crossingFoldTest t).AvoidsZero A planeProjection C
  avoids_alignedFold : (Multijet.alignedFoldTest t).AvoidsZero A planeProjection C
  avoids_alignedCrossings : (Multijet.alignedCrossingsTest t).AvoidsZero A planeProjection C
structure SeparatedPoint (A:PerturbationRegion) {W:FramedSurface} (C:Set (GenericProjection.SurfaceChart W)) (y:TransversePlane) (t:ℝ) : Prop where
  avoids_stationary : (Multijet.stationaryTest y).AvoidsZero A planeProjection C
  avoids_rankDrop : (Multijet.rankDropTest y).AvoidsZero A planeProjection C
  avoids_doublePoint : (Multijet.doublePointTest y t).AvoidsZero A planeProjection C
  avoids_alignedCrossing : (Multijet.alignedCrossingTest y t).AvoidsZero A planeProjection C

variable {A:PerturbationRegion} {W:FramedSurface} {C:Set (GenericProjection.SurfaceChart W)}
local macro "check_d" : term => `(by simp [TransversePlane, finrank_prod])

lemma generic_avoidance : AlmostEveryPerturbation A planeProjection C (fun _ D=> AvoidsDegeneracies A D) :=
  ((degenerateCuspTest_regular.generic_avoidance check_d).and
    ((cuspCrossingTest_regular.generic_avoidance check_d).and ((tangentTripleTest_regular.generic_avoidance check_d).and
      (quadrupleTest_regular.generic_avoidance check_d)))).mono fun _ _ h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩

lemma generic_separation (y:TransversePlane) (t:ℝ) : AlmostEveryPerturbation A planeProjection C (fun _ D=> SeparatedPoint A D y t) :=
  (((stationaryTest_regular y).generic_avoidance check_d).and
    (((rankDropTest_regular y).generic_avoidance check_d).and (((doublePointTest_regular y t).generic_avoidance check_d).and
      ((alignedCrossingTest_regular y t).generic_avoidance check_d)))).mono fun _ _ h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩

lemma generic_regularTime (t:ℝ) : AlmostEveryPerturbation A planeProjection C (fun _ D=> RegularTime A D t) :=
  ((generic_no_event t).and ((((foldPairTest_regular t).generic_avoidance check_d).and
    (((crossingFoldTest_regular t).generic_avoidance check_d).and (((alignedFoldTest_regular t).generic_avoidance check_d).and
      ((alignedCrossingsTest_regular t).generic_avoidance check_d)))))).mono fun _ _ h=>
        ⟨h.1.1,h.1.2,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

end Multijet

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection
