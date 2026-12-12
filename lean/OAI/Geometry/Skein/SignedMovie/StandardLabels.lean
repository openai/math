import OAI.Geometry.Skein.BallOperations.VacuumUnit
import OAI.Geometry.Skein.Projection.BoundaryDegrees
import OAI.Geometry.Skein.Projection.SlabPullback
import OAI.Geometry.Skein.SignedMovie.ConeChart
import OAI.Geometry.Skein.SignedMovie.Framing
import OAI.Geometry.Skein.SignedMovie.Naturality

/-!
A generic projection realizes the standard label system of a boundary link. For empty boundary, a
scalar movie acts on the vacuum by that scalar.
-/

namespace OAI.Geometry.Skein.SignedMovie

noncomputable section

open Lee Lee.Khovanov _root_.OAI.Geometry.Skein.SignedMovie.Projection Projection.BallEvaluation
open Skein ExoticSphere.SectorClosure BallOperations

open scoped DirectSum

structure ComplexPresentation (K : FramedLink) (X : FilteredComplex) where
  linkCone : PresentsLink K
  realization : ClosedTangles.RealizedComplex X
  word_eq : realization.word = Skein.Projection.closedWord linkCone.link.curve
  shift_eq_framing : realization.realization.shift = linkCone.link.curve.framingNumber

def ComplexPresentation.linkPresentation {K : FramedLink} {X : FilteredComplex}
    (l : ComplexPresentation K X) :
    LinkPresentation K :=
  ⟨l.linkCone, _, l.realization, l.word_eq, l.shift_eq_framing⟩

open Khovanov

abbrev ComplexPresentations (F : DiagramChoice) :=
  ∀ K, ComplexPresentation K (F K).normalizedCube.reesComplex

def labelSystem {F : DiagramChoice} (l : ComplexPresentations F) :
    LabelSystem (gradedSpaces F) where
  presentation K := (l K).linkPresentation
  pieceEquiv K j := (F K).normalizedCube.reesEquiv j

end

end OAI.Geometry.Skein.SignedMovie

namespace OAI.Geometry.Skein.SignedMovie

noncomputable section

open Lee Lee.Khovanov _root_.OAI.Geometry.Skein.SignedMovie.Projection Projection.BallEvaluation
open Skein Khovanov

variable {L : FramedLink}

open Projection Set Filter Metric Khovanov.PlanarDiagram.ColumnSubdivision.Resolution

structure GenericProjection (d : LinkChart L) (e : PlanarDiagram.ColumnSubdivision d.drawing) where
  shear : ℝ
  generic : (shearedCurve d.drawing shear).generic
  homeomorph : Projection.AmbientHomeomorph
  radialIsometry : RadialIsometry homeomorph
  positive : PositiveAtInfinity homeomorph
  agrees_near_disk :
    ∃r, 0 < r ∧ d.drawing.support ⊆ closedBall (0 : DiagramSpace) r ∧
      ∀ᶠv in nhdsSet (shearedCoords shear '' closedBall (0 : DiagramSpace) r),
        homeomorph (1, v) = ConeChart.liftedChart d shear v
  sweep : ArcDiagram.Sweep e shear

variable {d : LinkChart L} {e : PlanarDiagram.ColumnSubdivision d.drawing}

theorem exists_genericProjection (p : d.Positive) (e : PlanarDiagram.ColumnSubdivision d.drawing) :
    Nonempty (SignedMovie.GenericProjection d e) := by
  obtain ⟨a, n⟩ := exists_generic_shear e.compact e.regular
  obtain ⟨r, q, t⟩ := e.compact.isBounded.subset_ball_lt 0 (0 : DiagramSpace)
  obtain ⟨_, _, u, v, f⟩ :=
    ConeChart.exists_coneChart d a ((isCompact_closedBall (0 : DiagramSpace) r).image
        (shearedCoords a).continuous)
      ((convex_closedBall _ _).linear_image (shearedCoords a).toLinearEquiv.toLinearMap)
      ⟨_, mem_closedBall_self q.le, map_zero (shearedCoords a)⟩ p
  exact ⟨⟨a, n, _, u, v.positiveAtInfinity, ⟨r, q, t.trans ball_subset_closedBall, f⟩,
        ArcDiagram.sweep e a n⟩⟩

namespace GenericProjection
variable (b : SignedMovie.GenericProjection d e)

theorem agreesNearCurve : ConeChart.AgreesNearCurve d b.shear b.homeomorph := by
  obtain ⟨r, _, h, k⟩ := b.agrees_near_disk
  refine ⟨b.radialIsometry, fun n => k.filter_mono (nhds_le_nhdsSet (s := (_ '' _))
        ⟨_, h ((mem_shearedCurve ..).mp n),
     (shearedCoords _).apply_symm_apply _⟩)⟩

def framedLink : GenericLink where
  curve := shearedCurve d.drawing b.shear
  zeroOffSupport := zeroOffSupport_shearedCurve _ _
  regular := regular_shearedCurve _ _ e.compact
  generic := b.generic

def linkCone : PresentsLink L where
  link := b.framedLink
  chart := b.homeomorph
  locallyInvertible := b.radialIsometry.locallyInvertible
  surface := coordinateSurface L.cone
  regularCone := (EvaluationData.canonical L).surface_eq ▸ (EvaluationData.canonical L).regularCone
  radial := b.radialIsometry
  positiveAtInfinity := b.positive
  pullsBack := b.agreesNearCurve.pullsBack_cone b.framedLink rfl
  surface_eq := rfl

def complexPresentation : ComplexPresentation L (normalizedCube e).reesComplex where
  linkCone := b.linkCone
  realization := b.sweep.presentation
  word_eq := rfl
  shift_eq_framing := (Framing.framingNumber_shear e _).symm

def ofDiagram (u : Khovanov.Diagram L) : SignedMovie.GenericProjection u.chart u.projection :=
  Classical.choice (exists_genericProjection u.positive _)

end GenericProjection

def genericProjections (F : DiagramChoice) (K : FramedLink) := GenericProjection.ofDiagram (F K)

def ofGenericProjections {F : DiagramChoice} (a : ∀K, SignedMovie.GenericProjection (F K).chart
      (F K).projection) :
    ComplexPresentations F :=
  fun K => (a K).complexPresentation

def complexPresentations (F : DiagramChoice) : ComplexPresentations F :=
  ofGenericProjections (genericProjections F)

end

end OAI.Geometry.Skein.SignedMovie

namespace OAI.Geometry.Skein.SignedMovie

noncomputable section

open Skein DiskReading Khovanov
open EulerShift
open BallOperations

def standardLabels : LabelSystem (gradedSpaces Diagram.chooseDiagram) :=
  labelSystem (complexPresentations Diagram.chooseDiagram)

def nullaryValue {R} (d : NullaryDrawing R) : (gradedSpaces Diagram.chooseDiagram).Total R :=
  standardLabels.nullaryValue d

end

end OAI.Geometry.Skein.SignedMovie

namespace OAI.Geometry.Skein.SignedMovie.EmptyBoundary

noncomputable section
open scoped ContDiff _root_.Topology Classical Matrix

open Skein DiskReading
open BallOperations
open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles Projection Projection.BallEvaluation
open Lee.Complexes.ChainComplex Lee.Contraction Lee.BasedTangle Lee.Diagram Matrix
open Set Filter Function
open EulerShift OAI.Topology.AlexanderSpanier

variable {L : FramedLink} {p : ClosedMap}

structure HasScalar (p : ClosedMap) (c : ℂ) : Prop where
  source_eq : p.source = ClosedTangles.emptyWord
  target_eq : p.target = ClosedTangles.emptyWord
  shift_zero : p.q = 0
  coeff_eq : p.f p.target.basedComplex.baseState p.source.basedComplex.baseState = c

open Matrix

def scalarMovie (c : ℂ) : ClosedMap :=
  ⟨ClosedTangles.emptyWord, ClosedTangles.emptyWord, 0, c • 1,
      (ClosedTangles.emptyWord.basedComplex.complex.Hom _ _ _).smul_mem _
      Complexes.ChainComplex.one_mem_hom⟩

variable {c : ℂ}

lemma HasScalar.eq_scalarMovie (h : HasScalar p c) : p = scalarMovie c := by
  obtain ⟨a, b, q, y⟩ := h
  cases p
  cases a
  cases b
  cases q
  apply MovieMap.eq_mk rfl
  ext i j
  obtain rfl : i = ClosedTangles.emptyWord.basedComplex.baseState.val :=
    Subsingleton.elim (α := vacuumReference.complex.States) _ _
  obtain rfl : j = ClosedTangles.emptyWord.basedComplex.baseState.val :=
    Subsingleton.elim (α := vacuumReference.complex.States) _ _
  rwa [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

lemma HasScalar.of_eq (e : p = scalarMovie c) : HasScalar p c :=
  e.symm ▸ ⟨rfl, rfl, rfl, by
    dsimp only [scalarMovie]
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]⟩

lemma HasScalar.comp_one {q} (a : HasScalar p c) (b : HasScalar q 1) :
    HasScalar (p.vcomp q) c := by
  rw [a.eq_scalarMovie, b.eq_scalarMovie]
  apply HasScalar.of_eq
  unfold scalarMovie; rw [MovieMap.vcomp_mk]
  exact MovieMap.eq_mk (by simp) (by simp)

abbrev IsEmptyLink (K : FramedLink) := K.sheet.support=∅

lemma cone_eq_empty (u : IsEmptyLink L) : L.cone.support=∅ := by
  simp [FramedLink.cone, FramedSubmanifold.pushforward, FramedLink.cylinder, u]

lemma closedWord_eq_empty {M : GenericLink} (h : M.curve.support=∅) :
    Skein.Projection.closedWord M.curve = ClosedTangles.emptyWord := by
  apply ClosedReading.unique (BallEvaluation.closedReading M)
  refine ⟨0, 1, ?_, (empty_elementaryStrip ?_ zero_lt_one).reads⟩
  · intros v hv; exact False.elim (h.subset hv)
  simp [OrientedCurve.band, OrientedCurve.restrict, FramedCurve.curve, h]

lemma support_eq_empty {m : PresentsLink L} (u : IsEmptyLink L) : m.surface.support=∅ := by
  rw [m.surface_eq]
  simp [coordinateSurface, cone_eq_empty u]

lemma curve_eq_empty (m : PresentsLink L) (u : IsEmptyLink L) : m.link.curve.support=∅ := by
  apply eq_empty_of_forall_notMem
  intro v i
  have g : (1, v) ∈ (m.link.Cone 0).support := by
    change ((id (1 : ℝ))⁻¹•v + -(id (1 : ℝ))⁻¹ • (0 : Space)) ∈ m.link.curve.support ∧ (1 : ℝ) > 0
    simpa using i
  exact (support_eq_empty u).subset ((m.pullsBack (1, v)).mem.mpr g)

lemma support_eq_interior {d : NullaryDrawing L} (h : IsEmptyLink L) :
    ballSurface d = d.surface.support := by
  rw [←LinkPresentation.support_nullary, puncturedSheet, LinkPresentation.interiors_empty,
      compl_empty, inter_univ]
  apply inter_eq_left.mpr
  intro z e
  by_contra v
  have p := d.outer_collar _ (fun m => v (Metric.ball_subset_closedBall m))
  have f := p.eq_of_nhds
  rw [←d.surface.frame_ne, f, L.cone.frame_ne, cone_eq_empty h] at e
  exact e

private lemma hasScalar_identity {p : ClosedMap} (a : p.Homotopic emptyIdentity) :
    HasScalar p 1 := by
  cases a
  next t =>
    refine ⟨rfl, rfl, rfl, (t.eq_on_isolated ClosedTangles.emptyWord.basedComplex.baseState.prop
          ClosedTangles.emptyWord.basedComplex.baseState.prop).trans
      (Matrix.one_apply_eq _)⟩

private lemma hasScalar_empty {l m} {W : FramedSurface} (h : W.support=∅) (a : SurfaceMap l m W p) :
    HasScalar p 1 := by

  obtain ⟨r, Z, f, v, k, y⟩ := a
  have e : Z = 0 := FramedSurface.eq_of_agreeAt fun x =>
     v.zeroOffSupport.copy (fun n => h.subset ((k.pull x).mem.mpr n))
  exact hasScalar_identity (LimitingMovieMap.unique (e ▸ y : LimitingMovieMap 0 p)
    (.of_forall (fun a => (eventually_gt_atTop a).mono
      (fun b i => ClosedMovieMap.empty a b i))))

lemma hasScalar_changeProjection {m n : PresentsLink L} {d : NullaryDrawing L} (u : IsEmptyLink L)
    (t : BallEvaluation.RepresentsMap m.conePresentation [] d.surface p) (r : HasScalar p c) :
    ∃p, BallEvaluation.RepresentsMap n.conePresentation [] d.surface p ∧ HasScalar p c := by
  have v := (LinkPresentation.ofCone m).valid_nullary d
  obtain ⟨q, i⟩ :=
    exists_reparametrizationMap m.toParametrizedCone n.toParametrizedCone
      (m.surface_eq.trans n.surface_eq.symm)
  exact ⟨_, RepresentsMap.postcompose (b := n.conePresentation) v t i,
      r.comp_one (hasScalar_empty (support_eq_empty u) i.2)⟩

def HasValue (d : NullaryDrawing L) (c : ℂ) :=
  ∃m : PresentsLink L, ∃p, BallEvaluation.RepresentsMap m.conePresentation [] d.surface p ∧
    HasScalar p c

lemma hasValue_empty {d : NullaryDrawing L} (u : IsEmptyLink L) (i : ballSurface d=∅) :
    HasValue d 1 := by
  let s := LinkPresentation.standard L
  obtain ⟨p, t⟩ := (s.valid_nullary d).exists_map
  refine ⟨s.linkCone, _, t, ?_⟩
  rw [support_eq_interior u] at i
  obtain ⟨_, _, a⟩ := t
  exact hasScalar_empty (by simp [coordinateSurface, i]) a

end

end OAI.Geometry.Skein.SignedMovie.EmptyBoundary

namespace OAI.Geometry.Skein.SignedMovie.EmptyBoundary

noncomputable section
open scoped ContDiff _root_.Topology Classical Matrix

open Skein DiskReading
open BallOperations
open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles Projection Projection.BallEvaluation
open Lee.Complexes.ChainComplex Lee.Contraction Lee.BasedTangle Lee.Diagram Matrix
open Set Filter Function
open EulerShift OAI.Topology.AlexanderSpanier

open Khovanov
variable {G : Type} [Fintype G] [DecidableEq G] {n : ℕ} {C : Cube G n} {T : NormalizedCube C}
open OAI.Geometry.Skein.Lee.Khovanov.FilteredComplex (unitComplex vacuum)
local notation "vac0" => Khovanov.FilteredComplex.unitComplex

variable (a : CubeComparison T ClosedTangles.emptyWord.basedComplex.complex)

abbrev vertexIndex (t : (ClosedTangles.emptyWord.basedComplex.complex).gradedSum.Vertex) :=
  a.vertexEquiv t

include a
def stateEquiv : ClosedTangles.emptyWord.basedComplex.complex.States ≃ C.State :=
  Equiv.sigmaCongr a.vertexEquiv a.stateEquiv

theorem subsingleton_cubeBasis : Subsingleton C.State := by
  have : Subsingleton ClosedTangles.emptyWord.basedComplex.complex.States :=
    inferInstanceAs (Subsingleton ClosedTangles.vacuumReference.complex.States)
  exact (stateEquiv a).symm.subsingleton

abbrev emptyState := ClosedTangles.emptyWord.basedComplex.baseState.val

abbrev vacuumIndex := stateEquiv a emptyState

variable (ph : a.phase (a.vertexEquiv emptyState.1) = 1)

lemma isEmpty_loops : IsEmpty (Orbit (C.permutation (vacuumIndex a).1)) := by
  refine ⟨fun x => ?_⟩
  have z :
      Sigma.mk (vacuumIndex a).1 (fun _ => false) = (Sigma.mk (vacuumIndex a).1 (fun _ => true) :
          C.State) :=
    (subsingleton_cubeBasis a).elim ..
  exact Bool.false_ne_true (congrFun (eq_of_heq (Sigma.mk.inj z).2) x)

include ph
lemma matrix_vacuum :
    a.signedColumns.matrix emptyState (vacuumIndex a) = 1 := by
  have k := a.signedColumns_same_vertex emptyState.2 ((vacuumIndex a).2)
  rw [ph, one_mul] at k
  have : IsEmpty (Orbit (C.permutation (a.vertexEquiv emptyState.1))) := isEmpty_loops a
  exact k.trans
    (by set_option backward.isDefEq.respectTransparency false in simp [LeeFrobenius.tensorBasisChange, OrbitLabels.tensor])

omit a ph in
lemma sum_states (f : ClosedTangles.emptyWord.basedComplex.complex.States → ℂ) :
    ∑k, f k = f emptyState := by
  have : Unique ClosedTangles.emptyWord.basedComplex.complex.States :=
    ⟨⟨emptyState⟩, fun _ => Subsingleton.elim (α := ClosedTangles.vacuumReference.complex.States) ..⟩
  exact (Fintype.sum_unique f).trans (congrArg _ (Subsingleton.elim ..))

lemma invMatrix_vacuum :
    a.signedColumns.inverseMatrix (vacuumIndex a) emptyState = 1 := by
  have z := congrFun (congrFun a.chainEquiv.basisMaps_inverse.2 (vacuumIndex a)) (vacuumIndex a)
  have := @Matrix.one_apply_eq _ ℂ T.reesComplex.decEqIndex _
  erw [this, mul_apply, sum_states, matrix_vacuum a ph, mul_one] at z
  exact z

omit ph in
set_option backward.isDefEq.respectTransparency false in
lemma degree_vacuum (b : T.framingShift = 0) :
    T.gr (vacuumIndex a) = 0 := by
  have : IsEmpty (Orbit (C.permutation (a.vertexEquiv emptyState.1))) := isEmpty_loops a
  apply Eq.trans (a.degree_eq emptyState.1 (vacuumIndex a).2)
  rw [degree, Fintype.sum_empty, b]
  show ((0 : ℤ), (0 : ℤ)+0-0) = _
  rw [add_zero, sub_zero]
  rfl

omit a ph in
def presentation (x : ClosedTangles.ClosedWord) (u : CubeComparison T x.basedComplex.complex) :
    ClosedTangles.RealizedComplex T.reesComplex :=
  ⟨x, u.chainEquiv⟩

lemma apply_vacuum {p : ClosedMap} {c : ℂ} (r : HasScalar p c)
    (f : FilteredMap vac0 T.reesComplex)
    (h : SignedMovie.Realizes .vacuum (presentation ClosedTangles.emptyWord a) p f)
      (g : f.shift = 0) :
    T.framingShift = 0 ∧ f.gradedMap FilteredComplex.vacuum = fun _ => c := by
  rw [r.eq_scalarMovie] at h
  have b := h.shift_eq
  rw [g] at b
  change 0 = (0 : ℤ)+0-T.framingShift at b
  have v : T.framingShift=0 := by omega
  refine ⟨v, ?_⟩
  have y :
      f.matrix = ClosedTangles.vacuumRealization.inBasis a.chainEquiv.toBasisMaps
        ((c : ℂ) • 1) := by
    rw [h.unique (Realizes.realizes_conjugateMap _ _ _ _ _)]
    unfold Realizes.conjugateMap Gauge.normalize
    show Gauge.scalar ClosedTangles.emptyWord ClosedTangles.emptyWord ((0 : ℤ)+0-T.framingShift) •
      ClosedTangles.vacuumRealization.inBasis a.chainEquiv.toBasisMaps ((c : ℂ) • 1) = _
    rw [←b]
    rw [Gauge.scalar_self, one_smul]

  ext k
  obtain rfl : k = vacuumIndex a := (subsingleton_cubeBasis a).elim _ _
  simp only [FilteredMap.gradedMap, mulVecLin_apply, Matrix.mulVec, dotProduct]
  rw [show ∀ u : (vac0).Index→ℂ, (∑i, u i) = u () from fun u => Fintype.sum_unique (ι := Unit) u]
  simp only [FilteredComplex.vacuum, mul_one]
  change (if (T.gr (vacuumIndex a)).2 = (0 : ℤ)+f.shift then _ else _) = c
  rw [ite_eq_left (by rw [g, degree_vacuum a v];rfl), y]
  unfold ClosedTangles.BasisMaps.inBasis
  erw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
     Matrix.smul_apply, smul_eq_mul]
  erw [Matrix.mul_apply, sum_states, invMatrix_vacuum a ph, one_mul]
  have : vacuumRealization.matrix emptyState () = 1 := by
    change ((1 : Matrix vacuumReference.complex.States vacuumReference.complex.States ℂ) emptyState
        vacuumReference.state) = 1
    rw [show emptyState = vacuumReference.state from Subsingleton.elim
        (α := vacuumReference.complex.States) ..]
    apply Matrix.one_apply_eq
  rw [this, mul_one]
omit a ph

lemma apply_vacuum_of_empty {x : ClosedTangles.ClosedWord}
    (a : CubeComparison T x.basedComplex.complex)
    (ph : a.phase (a.vertexEquiv x.basedComplex.baseState.val.1) = 1)
    (e : x = ClosedTangles.emptyWord)
    {p : ClosedMap} {c : ℂ} (r : HasScalar p c)
    (f : FilteredMap vac0 T.reesComplex)
    (h : SignedMovie.Realizes .vacuum (presentation x a) p f) (g : f.shift = 0) :
    T.framingShift = 0 ∧ (∀i, T.gr i = 0) ∧ f.gradedMap FilteredComplex.vacuum = fun _ => c := by
  subst x
  obtain ⟨v, q⟩ := apply_vacuum a ph r f h g
  refine ⟨v, fun i => (subsingleton_cubeBasis a).elim (vacuumIndex a) i ▸ degree_vacuum a v, q⟩

end

end OAI.Geometry.Skein.SignedMovie.EmptyBoundary

namespace OAI.Geometry.Skein.SignedMovie.EmptyBoundary

noncomputable section
open scoped ContDiff _root_.Topology Classical Matrix

open Skein DiskReading
open BallOperations
open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles Projection Projection.BallEvaluation
open Lee.Complexes.ChainComplex Lee.Contraction Lee.BasedTangle Lee.Diagram Matrix
open Set Filter Function
open EulerShift OAI.Topology.AlexanderSpanier

open Khovanov
variable {L : FramedLink}

variable (u : IsEmptyLink L)
include u

def emptyFilling : NullaryDrawing L where
  ball i := (not_lt_bot i.isLt).elim
  surface := FramedSubmanifold.empty _ _ _
  interior i := (not_lt_bot i.isLt).elim
  disjoint_balls := fun {i} _ _ => (not_lt_bot i.isLt).elim
  center_not_mem i := (not_lt_bot i.isLt).elim
  collar i := (not_lt_bot i.isLt).elim
  outer_collar x _ := Eventually.of_forall fun y => by
     rw [L.cone.frame_zero_off_support _ (by rw [cone_eq_empty u];exact id)]
     rfl
  compact_exterior := by simp [PuncturedSurface.exteriorSurface,FramedSubmanifold.empty]

lemma support_emptyFilling : ballSurface (emptyFilling u) = ∅ := by rw [support_eq_interior u];rfl

lemma realizes_scalar (F : DiagramChoice) {d : NullaryDrawing L} {c : ℂ}
    (h : HasValue d c) :
    let s := (labelSystem (complexPresentations F)).presentation L
    let T := (F L).normalizedCube
    T.framingShift = 0 ∧ (∀i, T.gr i = 0) ∧ ∃f, LinkPresentation.RepresentsNullary s d f ∧ f.shift =
      0 ∧
    f.gradedMap FilteredComplex.vacuum = fun _ => c := by

  let a := genericProjections F L
  let s := a.complexPresentation.linkPresentation
  obtain ⟨m, p, t, r⟩ := h
  obtain ⟨q, v, j⟩ := hasScalar_changeProjection (m := m) (n := s.linkCone) u t r
  have q0 := j.shift_zero
  have x : Skein.Projection.closedWord s.linkCone.link.curve = ClosedTangles.emptyWord :=
    closedWord_eq_empty (curve_eq_empty s.linkCone u)
  obtain ⟨f, y⟩ :=
    Realizes.exists_filteredMap ClosedTangles.RealizedComplex.vacuum s.realization j.source_eq
        (j.target_eq.trans x.symm)
  have p' : LinkPresentation.RepresentsNullary s d f := ⟨_, v, y⟩
  have b : f.shift = 0 := by
    rw [p'.shift_eq]
    unfold ballShift
    have t := (v.eulerCount (s.valid_nullary d)).euler_eq
    rw [LinkPresentation.support_nullary] at t;rw [t, q0];simp
  have z := apply_vacuum_of_empty a.sweep.cubeComparison a.sweep.phase_initial x j f y b
  exact ⟨z.1, z.2.1, f, p', b, z.2.2⟩

private lemma grade_eq_zero (F : DiagramChoice) (i : (F L).normalizedCube.reesComplex.Index) :
    (F L).normalizedCube.reesComplex.degree i = 0 :=
  (realizes_scalar u F (hasValue_empty u (support_emptyFilling u))).2.1 _

private lemma isCycle_one (F : DiagramChoice) :
    (F L).normalizedCube.reesComplex.Cycle 0 (fun _ => 1) := by
  obtain ⟨f, h, v, q⟩ := (realizes_scalar u F (hasValue_empty u (support_emptyFilling u))).2.2
  have y := f.gradedMap_cycle FilteredComplex.vacuum_isCycle
  rw [zero_add, v, quantumShift_zero, q] at y
  exact y

def unitClass (F : DiagramChoice) : (F L).normalizedCube.homology 0 :=
  (F L).normalizedCube.toClass ⟨(fun _ => 1), ((F L).normalizedCube.mem_cycles_iff ..).mpr
      (isCycle_one u F)⟩

def unitLabel (F : DiagramChoice) : (gradedSpaces F).Total L :=
  (gradedSpaces F).includeComponent L 0 (unitClass u F)

theorem unitLabel_ne_zero (F : DiagramChoice) : EmptyBoundary.unitLabel u F ≠ 0 := by
  intro e
  have h : unitClass u F = 0 := by
    erw [← DirectSum.lof_apply ℂ (M := (gradedSpaces F).Component L) 0 (unitClass u F)]
    change EmptyBoundary.unitLabel u F 0 = _
    rw [e]
    rfl
  let k := (F L).normalizedCube
  have r :=
    k.reesEquiv_class ⟨(fun _ => 1), ((F L).normalizedCube.mem_cycles_iff ..).mpr (isCycle_one u F)⟩
  change ((k.reesEquiv _) (unitClass u F)).val = k.reesComplex.cls (fun _ => 1) at r
  rw [h, map_zero] at r
  obtain ⟨z, m, n⟩ := k.reesComplex.bound (isCycle_one u F).1 r.symm

  have j : z = 0 := funext fun i => m i (by
    rw [grade_eq_zero u]
    decide)
  rw [j, map_zero] at n
  have t : (0 : ℂ) = 1 :=
    congrFun n (⟨∅, fun _ => false⟩ : (PlanarDiagram.ColumnSubdivision.Resolution.cube
          (F L).projection).State)
  exact zero_ne_one t

lemma label_eq_smul (F : DiagramChoice) {d : NullaryDrawing L} {c : ℂ} (v : HasValue d c) :
    (labelSystem (complexPresentations F)).nullaryValue d = c • EmptyBoundary.unitLabel u F := by
  let s := labelSystem (complexPresentations F)
  obtain ⟨f, h, i, g⟩ := (realizes_scalar u F v).2.2
  apply (s.homologyEquiv L).injective
  rw [LabelSystem.homologyEquiv_nullaryValue, map_smul, EmptyBoundary.unitLabel,
      LabelSystem.homologyEquiv_incl, FilteredMap.homologyMap_eq
     (((s.presentation L).represents_nullaryMap _).homotopic h)]
  erw [Homology.unit, FilteredMap.homologyMap_incl]
  erw [← map_smul (Homology.incl (s.presentation L).complex _)]
  apply Homology.congr_incl (by rw[i];rfl)
  refine (FilteredMap.degreeMap_class _ 0 _ (u := FilteredComplex.vacuum) rfl).trans ?_
  let k := (F L).normalizedCube
  rw [g]
  change k.reesComplex.cls _ = c • k.reesComplex.cls (fun _ => 1)
  rw [← map_smul]
  exact congrArg _ (funext fun i => (mul_one c).symm)

end

end OAI.Geometry.Skein.SignedMovie.EmptyBoundary
