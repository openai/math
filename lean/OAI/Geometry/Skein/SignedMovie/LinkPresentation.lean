import OAI.Geometry.Skein.BallOperations.BinaryDrawings
import OAI.Geometry.Skein.Projection.EvaluationLaws
import OAI.Geometry.Skein.SignedMovie.ChangeOfBasis

/-!
Present a boundary link by a cone and a filtered complex with the corresponding framing shift.
Changes of presentation identify the label groups and their induced maps.
-/

/-! ## Mixed presentations on *actual* links and surfaces -/

namespace OAI.Geometry.Skein.SignedMovie

noncomputable section

open Lee Lee.Khovanov Projection Projection.BallEvaluation
open Skein ExoticSphere.SectorClosure BallOperations

open OAI.Geometry.Skein.EulerShift (ballSurface ballShift)

structure LinkPresentation (L : FramedLink) where
  linkCone : PresentsLink L
  complex : FilteredComplex
  realization : ClosedTangles.RealizedComplex complex
  word_eq : realization.word = closedWord linkCone.link.curve
  shift_eq_framing : realization.realization.shift = linkCone.link.curve.framingNumber

namespace LinkPresentation
variable {L R : FramedLink}

abbrev cone (s : LinkPresentation L) := s.linkCone.conePresentation

def inputBall (s : LinkPresentation L) (p : Port) := InputBall.mk p s.cone

/-- Arbitrary dot bases. -/
def ofCone (p : PresentsLink L)
    (v : ClosedTangles.CircleDecompositions (closedWord p.link.curve).basedComplex.complex :=
        ClosedTangles.CircleDecompositions.arbitrary _) : LinkPresentation L where
  linkCone := p
  complex := v.complex p.link.curve.framingNumber
  realization := ⟨_, v.realization _⟩
  word_eq := rfl
  shift_eq_framing := rfl

def standard (L) := ofCone (EvaluationData.canonical L)

def evaluationData (s : ∀ L, LinkPresentation L) : EvaluationData where
  presentation L := (s L).linkCone
  linkHomology L := (s L).complex
  representative L := (s L).realization
  word_eq L := (s L).word_eq
  framing_eq L := (s L).shift_eq_framing

open Lee.BasedTangle Lee.Diagram

variable (s : LinkPresentation L) (t : LinkPresentation R)

@[simp] theorem interiors_empty : InputBall.interiors [] = ∅ := by ext; simp [InputBall.interiors]

@[simp] theorem interiors_singleton (x : InputBall) : InputBall.interiors [x] = x.port.inside := by
  ext; simp [InputBall.interiors]

theorem support_unary (d : UnaryDrawing L R) :
    puncturedSheet [s.inputBall (d.ball 0)] d.surface = ballSurface d := by
  unfold puncturedSheet
  change _ = d.surface.support ∩ d.ballInteriorsᶜ ∩ _
  rw [interiors_singleton, show d.ballInteriors = (d.ball 0).inside from by ext; simp [PuncturedSurface.ballInteriors]]
  rfl

theorem support_nullary (d : NullaryDrawing R) :
    puncturedSheet [] d.surface = ballSurface d := by
  unfold puncturedSheet
  change _ = d.surface.support ∩ d.ballInteriorsᶜ ∩ _
  rw [interiors_empty, show d.ballInteriors = ∅ from by simp [PuncturedSurface.ballInteriors]]

theorem valid_unary (d : UnaryDrawing L R) :
    ValidSheet t.cone [s.inputBall (d.ball 0)] d.surface :=
  ValidSheet.holds
    (fun x h => List.mem_singleton.mp h ▸ Collar.ok (d.center_not_mem 0) (d.collar 0))
    (fun x h => List.mem_singleton.mp h ▸ d.interior 0)
    (by simp)
    d.outer_collar
    (show IsCompact (puncturedSheet _ _) from (s.support_unary d).symm ▸ d.compact_exterior)

theorem valid_nullary (d : NullaryDrawing R) :
    ValidSheet t.cone [] d.surface :=
  ValidSheet.holds (by simp) (by simp) .nil d.outer_collar
    (show IsCompact (puncturedSheet [] _) from (support_nullary d).symm ▸ d.compact_exterior)

/-- Pushed `ConePresentation`, leaving the diagram *unchanged*. -/
abbrev pushforward (f : LinkEquiv L R) (v : MovieEvaluation.RealizableReparam f)
    (s : LinkPresentation L) :=
  transportCone s.cone f (EvaluationData.extendsPositively v)

def RepresentsUnary (s : LinkPresentation L) (t : LinkPresentation R) (d : UnaryDrawing L R)
    (a : FilteredMap s.complex t.complex) : Prop :=
  ∃ p, RepresentsMap t.cone [s.inputBall (d.ball 0)] d.surface p ∧
    Realizes s.realization t.realization p a

def RepresentsNullary (t : LinkPresentation R) (d : NullaryDrawing R)
    (a : FilteredMap FilteredComplex.unitComplex t.complex) : Prop :=
  ∃ p, RepresentsMap t.cone [] d.surface p ∧ Realizes .vacuum t.realization p a

/-- Chain presentation of reparametrization of the rim. `v` is the relative-ball form of
positivity. -/
def RepresentsBoundary (s : LinkPresentation L) (t : LinkPresentation R) (f : LinkEquiv L R)
    (v : MovieEvaluation.RealizableReparam f)
    (a : FilteredMap s.complex t.complex) : Prop :=
  ∃ p, ReparametrizationMap (pushforward f v s).toParametrizedCone t.linkCone.toParametrizedCone p ∧
    Realizes s.realization t.realization p a

theorem represents_cylinder (d : UnaryDrawing L L) (z : ℝ) (p : d.ball 0 = DiskReading.roundPort z)
    (q : d.surface = L.cone) : RepresentsUnary s s d (FilteredMap.id _) := by
  exact ⟨_, by rw [p, q, s.word_eq]; exact identity_map, Realizes.id _⟩

theorem pushforward_id :
    (pushforward (.refl L) (MovieEvaluation.realizableReparam_refl L) s).toParametrizedCone =
      s.linkCone.toParametrizedCone := by
  have i : RadialLift.ambientMap (LinkEquiv.refl L).map = 1 := by

    ext1 y
    rw [(RadialLift.ambientMap_spec _).1]
    unfold RadialLift.coordinateMap RadialLift.euclideanMap
    change euclideanEquiv.symm (‖euclideanEquiv y‖ • (RadialCoordinates.direction _ :
          AmbientSpace)) = y
    by_cases i : (euclideanEquiv y) = 0
    · exact euclideanEquiv.injective (by simp [i])
    rw [RadialCoordinates.direction_val i, smul_inv_smul₀ (norm_ne_zero_iff.mpr i),
        euclideanEquiv.symm_apply_apply]
  have ext {x y : ConeChart} (a : x.link = y.link) (b : x.chart = y.chart) : x = y := by
    cases x; cases y; cases a; cases b; rfl
  have k :
      (pushforward (.refl L) (MovieEvaluation.realizableReparam_refl L) s).toConeChart =
        s.cone.toConeChart :=
    ext rfl (by change RadialLift.ambientMap _ * _ = _; rw [i, one_mul])
  have red {a b : ParametrizedCone} (e : a.toConeChart = b.toConeChart)
      (h : a.surface = b.surface) :
      a = b := by
    cases a; cases b; cases e; cases h; rfl
  exact red k s.linkCone.surface_eq.symm

theorem represents_id :
    RepresentsBoundary s s (.refl L) (MovieEvaluation.realizableReparam_refl L)
      (FilteredMap.id _) := by
  refine ⟨_, ⟨(pushforward ..).surface_eq.trans s.linkCone.surface_eq.symm, ?_⟩, Realizes.id _⟩
  rw [s.word_eq, s.pushforward_id]
  exact identity_surfaceMap _

theorem represents_of_agreement {m : ConePresentation} {l r : List InputBall} {U V : FramedSheet}
    {p : ClosedMap}
    (a : ValidSheet m l U) (b : ValidSheet m r V)
    (e : List.Forall₂ EquivalentInputs l r) (h : Set.EqOn U.frame V.frame (InputBall.interiors l)ᶜ)
    (w : RepresentsMap m r V p) : RepresentsMap m l U p := by
  obtain ⟨_, y, t⟩ := w
  obtain ⟨_, s⟩ := exists_representatives l
  exact ⟨_, s, t.transport (exists_coneEquivalence a b e h s y).choose_spec.inv⟩

/-- All positive rim changes have signed presentations. -/
theorem exists_boundaryMap (f : LinkEquiv L R) (v : MovieEvaluation.RealizableReparam f) :
    ∃ a, RepresentsBoundary s t f v a := by
  obtain ⟨p, h⟩ :=
    exists_reparametrizationMap (pushforward f v s).toParametrizedCone t.linkCone.toParametrizedCone
      t.linkCone.surface_eq.symm
  obtain ⟨_, i⟩ :=
    Realizes.exists_filteredMap s.realization t.realization (h.ends.1.trans s.word_eq.symm)
    (h.ends.2.trans t.word_eq.symm)
  exact ⟨_, _, h, i⟩

theorem exists_unaryMap (d : UnaryDrawing L R) : ∃ a, RepresentsUnary s t d a := by
  obtain ⟨p, h⟩ := (s.valid_unary t d).exists_map
  have y : p.source = s.realization.word :=
    h.ends.1.trans ((Word.cat_nil ..).trans s.word_eq.symm)
  obtain ⟨_, i⟩ :=
    Realizes.exists_filteredMap s.realization t.realization y (h.ends.2.trans t.word_eq.symm)
  exact ⟨_, _, h, i⟩

theorem exists_nullaryMap (d : NullaryDrawing R) : ∃ a, RepresentsNullary t d a := by
  obtain ⟨p, h⟩ := (t.valid_nullary d).exists_map
  obtain ⟨_, i⟩ :=
    Realizes.exists_filteredMap .vacuum t.realization h.ends.1 (h.ends.2.trans t.word_eq.symm)
  exact ⟨_, _, h, i⟩

variable {s t}

theorem RepresentsUnary.homotopic {d} {a b}
    (p : RepresentsUnary s t d a) (q : RepresentsUnary s t d b) : a ≈ b := by
  obtain ⟨_, x, h⟩ := p; obtain ⟨_, y, i⟩ := q
  exact h.homotopic i (x.unique (s.valid_unary t d) y)

theorem RepresentsNullary.homotopic {d} {a b}
    (p : RepresentsNullary t d a) (q : RepresentsNullary t d b) : a ≈ b := by
  obtain ⟨_, x, h⟩ := p; obtain ⟨_, y, i⟩ := q
  exact h.homotopic i (x.unique (t.valid_nullary d) y)

theorem RepresentsBoundary.homotopic {f v} {a b}
    (p : RepresentsBoundary s t f v a) (q : RepresentsBoundary s t f v b) : a ≈ b := by
  obtain ⟨_, x, h⟩ := p; obtain ⟨_, y, i⟩ := q
  exact h.homotopic i (x.2.unique y.2)

private theorem framing_shift {p : ConePresentation} {xs S j} (h : RepresentsMap p xs S j) :
    totalFraming (xs.map InputBall.genericLink) = p.link.curve.framingNumber := by
  obtain ⟨_, w, i⟩ := h
  exact (congrArg totalFraming w.keys.symm).trans i.framing_sum

theorem RepresentsUnary.shift_eq {d a} (h : RepresentsUnary s t d a) : a.shift = ballShift d := by
  obtain ⟨p, w, i⟩ := h
  have e : s.linkCone.link.curve.framingNumber = t.linkCone.link.curve.framingNumber := by
    simpa only [totalFraming, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero] using! framing_shift w
  rw [i.shift_eq, s.shift_eq_framing, t.shift_eq_framing, e, add_sub_cancel_left]
  unfold ballShift
  have r := (w.eulerCount (s.valid_unary t d)).euler_eq
  rw [support_unary] at r
  rw [r, neg_neg]

theorem RepresentsNullary.shift_eq {d a} (h : RepresentsNullary t d a) : a.shift = ballShift d := by
  obtain ⟨p, w, i⟩ := h
  have e : 0 = t.linkCone.link.curve.framingNumber := framing_shift w
  rw [i.shift_eq, t.shift_eq_framing, ←e, sub_zero,
      show ClosedTangles.RealizedComplex.vacuum.realization.shift = 0 from rfl, zero_add]
  unfold ballShift
  have r := (w.eulerCount (t.valid_nullary d)).euler_eq
  rw [support_nullary] at r
  rw [r, neg_neg]

theorem RepresentsBoundary.shift_eq {f v a} (h : RepresentsBoundary s t f v a) : a.shift = 0 := by
  obtain ⟨p, w, i⟩ := h
  have e : s.linkCone.link.curve.framingNumber = t.linkCone.link.curve.framingNumber := by
    simpa only [totalFraming, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero] using!
      w.2.framing_sum
  rw [i.shift_eq, s.shift_eq_framing, t.shift_eq_framing, e, add_sub_cancel_left,
      w.quantumDegree_eq_zero]

end LinkPresentation

end

end OAI.Geometry.Skein.SignedMovie

namespace OAI.Geometry.Skein.SignedMovie.LinkPresentation

noncomputable section

open Lee Lee.Khovanov Projection Projection.BallEvaluation
open Skein ExoticSphere.SectorClosure BallOperations

open Lee.BasedTangle Lee.Diagram

variable {K L R : FramedLink} {u : LinkPresentation K} {s : LinkPresentation L}
  {t : LinkPresentation R}

theorem represents_reparam {d : UnaryDrawing K R} {d' : UnaryDrawing L R} {f : LinkEquiv K L}
    {a b} {v : MovieEvaluation.RealizableReparam f}
    (e : (d.ball 0).Reparametrization (d'.ball 0) f.map)
    (g : Set.EqOn d.surface.frame d'.surface.frame (d.ball 0).insideᶜ)
    (p : RepresentsBoundary u s f v a) (r : RepresentsUnary s t d' b) :
    RepresentsUnary u t d (a.thenMap b) := by
  obtain ⟨i, h, y⟩ := p; obtain ⟨j, k, z⟩ := r
  refine ⟨_, ?_, y.comp z⟩
  obtain ⟨n, l⟩ := BallEvaluation.compatible_transport (u.inputBall (d.ball 0))
    (s.inputBall (d'.ball 0)) f e (j := i) h
  obtain ⟨w, c⟩ := RepresentsMap.inputChange (l := []) (r := []) (s.valid_unary t d') k n
  unfold insertMap at c

  refine represents_of_agreement (u.valid_unary t d) w (.cons l List.Forall₂.nil)
    (by rw [interiors_singleton]; exact g) ?_
  erw [MovieMap.left, MovieMap.right] at c; exact c

theorem represents_of_frame_eq {d e : NullaryDrawing R}
    (h : d.surface.frame = e.surface.frame) {a}
    (x : RepresentsNullary t d a) :
    RepresentsNullary t e a := by
  obtain ⟨_, k, p⟩ := x
  exact ⟨_, k.shift (t.valid_nullary d) (t.valid_nullary e) .nil (by rw[h];exact Set.eqOn_refl _ _), p⟩

def IsComparisonMap (r w : LinkPresentation L) (a : FilteredMap r.complex w.complex) : Prop :=
  ∃ p, ReparametrizationMap r.linkCone.toParametrizedCone w.linkCone.toParametrizedCone p ∧
    Realizes r.realization w.realization p a

variable {w v : LinkPresentation R} {a : FilteredMap t.complex w.complex}

theorem isComparisonMap_iff :
    IsComparisonMap t w a ↔ t.RepresentsBoundary w (.refl R)
      (MovieEvaluation.realizableReparam_refl R) a := by
  unfold IsComparisonMap RepresentsBoundary; rw [pushforward_id]

theorem isComparisonMap_id (t : LinkPresentation R) : IsComparisonMap t t (.id _) :=
  isComparisonMap_iff.mpr t.represents_id

theorem IsComparisonMap.homotopic {b} (x : IsComparisonMap t w a)
    (h : IsComparisonMap t w b) : a ≈ b := (isComparisonMap_iff.mp x).homotopic
      (isComparisonMap_iff.mp h)

theorem IsComparisonMap.shift_eq (x : IsComparisonMap t w a) : a.shift = 0 :=
  (isComparisonMap_iff.mp x).shift_eq

theorem IsComparisonMap.comp {b} (x : IsComparisonMap t w a)
    (h : IsComparisonMap w v b) : IsComparisonMap t v (a.thenMap b) := by
  obtain ⟨_, i, y⟩ := x; obtain ⟨_, j, z⟩ := h
  exact ⟨_, reparametrization_comp i j, y.comp z⟩

theorem RepresentsUnary.change_target {d b} (x : RepresentsUnary s t d b)
    (h : IsComparisonMap t w a) :
    RepresentsUnary s w d (b.thenMap a) := by
  obtain ⟨_, i, y⟩ := x; obtain ⟨_, j, z⟩ := h
  exact ⟨_, i.postcompose (s.valid_unary t d) j, y.comp z⟩

theorem RepresentsNullary.change_target {d b} (x : RepresentsNullary t d b)
    (h : IsComparisonMap t w a) :
    RepresentsNullary w d (b.thenMap a) := by
  obtain ⟨_, i, y⟩ := x; obtain ⟨_, j, z⟩ := h
  exact ⟨_, i.postcompose (t.valid_nullary d) j, y.comp z⟩

theorem RepresentsUnary.change_source {r : LinkPresentation L} {d a b}
    (x : RepresentsUnary s t d b) (h : IsComparisonMap r s a) :
    RepresentsUnary r t d (a.thenMap b) :=
  represents_reparam (d' := d) (f := .refl L) (.of_same (.refl _)) (fun _ _ => rfl)
    (isComparisonMap_iff.mp h) x

/-- Theory rim gives literal chain representative on any actual cylinder with the changed port.
Thus all chain evaluations agree with that representative. -/
theorem RepresentsBoundary.represents_unary {d : UnaryDrawing L R} {f : LinkEquiv L R}
    {n : MovieEvaluation.RealizableReparam f}
    {z} {b}
    (x : RepresentsBoundary s t f n b)
    (m : z < 0)
    (e : (d.ball 0).Reparametrization (DiskReading.roundPort z) f.map)
    (g : Set.EqOn d.surface.frame R.cone.frame (d.ball 0).insideᶜ) :
    RepresentsUnary s t d b := by
  simpa only [FilteredMap.thenMap_id] using
    (represents_reparam (d' := cylinder R z m) e g x (t.represents_cylinder _ z rfl rfl))

def unaryMap (s : LinkPresentation L) (t : LinkPresentation R) (d : UnaryDrawing L R) :=
  (s.exists_unaryMap t d).choose

def nullaryMap (t : LinkPresentation R) (d : NullaryDrawing R) :=
  (t.exists_nullaryMap d).choose

def boundaryMap (s : LinkPresentation L) (t : LinkPresentation R) (f : LinkEquiv L R)
    (n : MovieEvaluation.RealizableReparam f) :=
  (s.exists_boundaryMap t f n).choose

def comparison (t w : LinkPresentation R) :=
  t.boundaryMap w (.refl _) (MovieEvaluation.realizableReparam_refl _)

theorem represents_unaryMap (s : LinkPresentation L) (t : LinkPresentation R)
    (d : UnaryDrawing L R) :
    RepresentsUnary s t d (unaryMap s t d) := (s.exists_unaryMap t d).choose_spec

theorem represents_nullaryMap (t : LinkPresentation R) (d : NullaryDrawing R) :
    RepresentsNullary t d (nullaryMap t d) := (t.exists_nullaryMap d).choose_spec

theorem represents_boundaryMap (s : LinkPresentation L) (t : LinkPresentation R) (f : LinkEquiv L R)
    (n : MovieEvaluation.RealizableReparam f) :
    RepresentsBoundary s t f n (boundaryMap s t f n) := (s.exists_boundaryMap t f n).choose_spec

theorem isComparisonMap_comparison (t w : LinkPresentation R) :
    IsComparisonMap t w (comparison t w) := isComparisonMap_iff.mpr (t.represents_boundaryMap w _ _)

theorem comparison_comp_reverse (t w : LinkPresentation R) :
    (comparison t w).thenMap (comparison w t) ≈ .id _ :=
  ((isComparisonMap_comparison _ _).comp (isComparisonMap_comparison _ _)).homotopic
    (isComparisonMap_id _)

/-- The **signed**, not projective, graded change of coordinates on label space. -/
def homologyEquiv (t w : LinkPresentation R) : Homology t.complex ≃ₗ[ℂ] Homology w.complex :=
  LinearEquiv.ofLinearMap (comparison t w).homologyMap (comparison w t).homologyMap
    (by rw [← FilteredMap.homologyMap_thenMap, FilteredMap.homologyMap_eq (w.comparison_comp_reverse t), FilteredMap.homologyMap_id])
    (by rw [← FilteredMap.homologyMap_thenMap, FilteredMap.homologyMap_eq (t.comparison_comp_reverse w), FilteredMap.homologyMap_id])

theorem homogeneous_homologyEquiv {j x} (h : Homology.Homogeneous j x) :
    Homology.Homogeneous j (homologyEquiv t w x) := by
  have g := (comparison t w).homogeneous_homologyMap h
  rw [(isComparisonMap_comparison t w).shift_eq, quantumShift_zero, add_zero] at g
  exact g

theorem homogeneous_homologyEquiv_iff {j x} :
    Homology.Homogeneous j x ↔ Homology.Homogeneous j (homologyEquiv t w x) :=
  ⟨homogeneous_homologyEquiv, fun h => (show homologyEquiv w t (homologyEquiv t w x) = x from
    LinearEquiv.symm_apply_apply (homologyEquiv t w) x) ▸ homogeneous_homologyEquiv (t := w) (w := t) h⟩

/-- Free choice of presentations and raw readings. -/
theorem unaryMap_changePresentation {v : LinkPresentation L} {d a}
    (g : RepresentsUnary v w d a) :
    (unaryMap s t d) ≈ ((comparison s v).thenMap a).thenMap (comparison w t) :=
  (s.represents_unaryMap _ _).homotopic
    ((g.change_source (s.isComparisonMap_comparison v)).change_target
      (w.isComparisonMap_comparison _))

theorem nullaryMap_changePresentation {d a} (g : RepresentsNullary w d a) :
    (nullaryMap t d) ≈ a.thenMap (comparison w t) :=
  (t.represents_nullaryMap _).homotopic (g.change_target (w.isComparisonMap_comparison _))

end

end OAI.Geometry.Skein.SignedMovie.LinkPresentation

/-! ## Transport to graded labels -/

namespace OAI.Geometry.Skein.SignedMovie

noncomputable section

open Lee Lee.Khovanov Projection Projection.BallEvaluation
open Skein ExoticSphere.SectorClosure BallOperations

open scoped DirectSum

namespace DegreeEquiv

variable {I : Type} [DecidableEq I] {M N : I → Type}
    [(i : I) → AddCommGroup (M i)] [(i : I) → Module ℂ (M i)]
    [(i : I) → AddCommGroup (N i)] [(i : I) → Module ℂ (N i)]

def sumMap (f : ∀ i, M i ≃ₗ[ℂ] N i) :
    (⨁ i, M i) →ₗ[ℂ] ⨁ i, N i :=
  DirectSum.toModule ℂ I _ fun i => (DirectSum.lof ℂ I N i).comp (f i).toLinearMap

theorem sumMap_lof (f : ∀ i, M i ≃ₗ[ℂ] N i) (i x) :
    sumMap f (DirectSum.lof ℂ I M i x) = DirectSum.lof ℂ I N i (f i x) := by
  rw [sumMap, DirectSum.toModule_lof]
  rfl

theorem sumMap_symm_comp (f : ∀ i, M i ≃ₗ[ℂ] N i) :
    (sumMap (fun i => (f i).symm)).comp (sumMap f) = .id := by
  ext i x : 2
  simp only [LinearMap.comp_apply, sumMap_lof, LinearEquiv.symm_apply_apply,
    LinearMap.id_apply]

def sumCongr (f : ∀ i, M i ≃ₗ[ℂ] N i) :
    (⨁ i, M i) ≃ₗ[ℂ] ⨁ i, N i :=
  LinearEquiv.ofLinearMap (sumMap f) _ (sumMap_symm_comp (fun i => (f i).symm)) (sumMap_symm_comp f)

end DegreeEquiv

structure LabelSystem (V : GradedSpaces) where
  presentation : ∀ K, LinkPresentation K
  pieceEquiv : ∀ K j, V.Component K j ≃ₗ[ℂ] HomologyPiece (presentation K).complex j

namespace LabelSystem
variable {V : GradedSpaces} (v : LabelSystem V) {L R : FramedLink} (K : FramedLink)

def homologyEquiv : V.Total K ≃ₗ[ℂ] Homology (v.presentation K).complex :=
  DegreeEquiv.sumCongr (I := Skein.Bidegree) (M := V.Component K)
    (N := HomologyPiece (v.presentation K).complex) (v.pieceEquiv K)

theorem homologyEquiv_incl (j) (x) :
    homologyEquiv v K (V.includeComponent K j x) =
      Homology.incl _ j ((v.pieceEquiv K) j x) := DegreeEquiv.sumMap_lof (I := Skein.Bidegree)
        (M := V.Component K) (N := HomologyPiece (v.presentation K).complex) (v.pieceEquiv K) j x

theorem homogeneous_homologyEquiv_iff {j x} :
    V.HasDegree j x ↔ Homology.Homogeneous j (homologyEquiv v K x) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, (homologyEquiv_incl v K j a).symm⟩
  rintro ⟨b, e⟩
  obtain ⟨a, rfl⟩ := ((v.pieceEquiv K) j).surjective b
  exact ⟨a, (homologyEquiv v K).injective ((homologyEquiv_incl v K j a).trans e)⟩

variable {K}

/-- In mixed coordinates. -/
def presentationEquiv (s : LinkPresentation K) : V.Total K ≃ₗ[ℂ] Homology s.complex :=
  (homologyEquiv v K).trans ((v.presentation K).homologyEquiv s)

theorem homogeneous_presentationEquiv_iff {s : LinkPresentation K} {j x} :
    V.HasDegree j x ↔ Homology.Homogeneous j (presentationEquiv v s x) :=
  (homogeneous_homologyEquiv_iff v K).trans (LinkPresentation.homogeneous_homologyEquiv_iff
      (t := (v.presentation K)) (w := s))

/-- Our signed movie map. -/
def unaryMap (d : UnaryDrawing L R) : V.Total L →ₗ[ℂ] V.Total R :=
  (homologyEquiv v R).symm.toLinearMap.comp
    ((((v.presentation L).unaryMap (v.presentation R) d).homologyMap).comp
        (homologyEquiv v L).toLinearMap)

def nullaryValue (d : NullaryDrawing R) : V.Total R :=
  (homologyEquiv v R).symm (((v.presentation R).nullaryMap d).homologyMap Homology.unit)

open Classical in

def boundaryMap (f : LinkEquiv L R) : V.Total L →ₗ[ℂ] V.Total R :=
  if h : MovieEvaluation.RealizableReparam f then
    (homologyEquiv v R).symm.toLinearMap.comp
      ((((v.presentation L).boundaryMap (v.presentation R) f h).homologyMap).comp
          (homologyEquiv v L).toLinearMap)
  else 0

variable {s : LinkPresentation L} {t : LinkPresentation R}

theorem homologyEquiv_unaryMap (d : UnaryDrawing L R) (x) :
    v.homologyEquiv R (v.unaryMap d x) = ((v.presentation L).unaryMap
        (v.presentation R) d).homologyMap (v.homologyEquiv L x) :=
  LinearEquiv.apply_symm_apply ..

theorem homologyEquiv_nullaryValue (d : NullaryDrawing R) :
    v.homologyEquiv R (v.nullaryValue d) = ((v.presentation R).nullaryMap d).homologyMap
      Homology.unit :=
  LinearEquiv.apply_symm_apply ..

theorem homologyEquiv_boundaryMap {f : LinkEquiv L R} (n : MovieEvaluation.RealizableReparam f)
    (x) :
    v.homologyEquiv R (v.boundaryMap f x) = ((v.presentation L).boundaryMap
        (v.presentation R) f n).homologyMap (v.homologyEquiv L x) := by
  rw [boundaryMap, dite_eq_left n]; exact LinearEquiv.apply_symm_apply ..

/-- Evaluate with any presentations and mixed readings. -/
theorem unaryMap_in_presentation {d : UnaryDrawing L R} {a}
    (p : LinkPresentation.RepresentsUnary s t d a) (x) :
    presentationEquiv v t (unaryMap v d x) = a.homologyMap (presentationEquiv v s x) := by
  unfold presentationEquiv
  rw [LinearEquiv.trans_apply, homologyEquiv_unaryMap, FilteredMap.homologyMap_eq
    (LinkPresentation.unaryMap_changePresentation (s := v.presentation L) (t := v.presentation R) p), FilteredMap.homologyMap_thenMap, FilteredMap.homologyMap_thenMap,
    LinearMap.comp_apply]
  exact LinearEquiv.apply_symm_apply ((v.presentation R).homologyEquiv t) _

theorem nullaryValue_in_presentation {d : NullaryDrawing R} {a}
    (p : LinkPresentation.RepresentsNullary t d a) :
    presentationEquiv v t (nullaryValue v d) = a.homologyMap Homology.unit := by
  unfold presentationEquiv
  rw [LinearEquiv.trans_apply, homologyEquiv_nullaryValue, FilteredMap.homologyMap_eq
    (LinkPresentation.nullaryMap_changePresentation (t := v.presentation R) p), FilteredMap.homologyMap_thenMap, LinearMap.comp_apply]
  exact LinearEquiv.apply_symm_apply ((v.presentation R).homologyEquiv t) _

open OAI.Geometry.Skein.EulerShift (ballShift)

theorem homogeneous_unaryMap (d : UnaryDrawing L R) {j x} :
    V.HasDegree j x → V.HasDegree (j+(0, ballShift d)) (unaryMap v d x) := by
  rw [v.homogeneous_homologyEquiv_iff, v.homogeneous_homologyEquiv_iff, v.homologyEquiv_unaryMap]
  intro h
  have k := ((v.presentation L).unaryMap (v.presentation R) d).homogeneous_homologyMap h
  rw [((v.presentation L).represents_unaryMap (v.presentation R) d).shift_eq] at k
  exact k

theorem homogeneous_nullaryValue (d : NullaryDrawing R) :
    V.HasDegree (0, ballShift d) (nullaryValue v d) := by
  rw [v.homogeneous_homologyEquiv_iff, homologyEquiv_nullaryValue]
  have k := ((v.presentation R).nullaryMap d).homogeneous_homologyMap Homology.homogeneous_unit
  rw [((v.presentation R).represents_nullaryMap d).shift_eq, zero_add] at k
  exact k

theorem homogeneous_boundaryMap {j} (f : LinkEquiv L R) {x} :
    V.HasDegree j x → V.HasDegree j (boundaryMap v f x) := by
  by_cases h : MovieEvaluation.RealizableReparam f
  · rw [v.homogeneous_homologyEquiv_iff, v.homogeneous_homologyEquiv_iff,
        homologyEquiv_boundaryMap _ h]
    intro w
    have k := ((v.presentation L).boundaryMap (v.presentation R) f h).homogeneous_homologyMap w
    rw [((v.presentation L).represents_boundaryMap (v.presentation R) f h).shift_eq,
        quantumShift_zero, add_zero] at k
    exact k
  intro _
  rw [boundaryMap, dite_eq_right h, LinearMap.zero_apply]; exact ⟨0, map_zero _⟩

theorem boundaryMap_id (K) : v.boundaryMap (.refl K) = LinearMap.id :=
  LinearMap.ext fun x => (v.homologyEquiv K).injective (by
    rw [homologyEquiv_boundaryMap _ (MovieEvaluation.realizableReparam_refl K),
        FilteredMap.homologyMap_eq
      (((v.presentation K).represents_boundaryMap _ _ _).homotopic (v.presentation K).represents_id), FilteredMap.homologyMap_id]
    rfl)

theorem unaryMap_cylinder (d : UnaryDrawing L L) (t : ℝ) (p : d.ball 0 = DiskReading.roundPort t)
    (e : d.surface = L.cone) :
    v.unaryMap d = LinearMap.id :=
  LinearMap.ext fun x => (v.presentationEquiv (LinkPresentation.standard L)).injective
    (v.unaryMap_in_presentation ((LinkPresentation.standard L).represents_cylinder d t p e) x |>.trans (by rw [FilteredMap.homologyMap_id];rfl))

end LabelSystem

end

end OAI.Geometry.Skein.SignedMovie

namespace OAI.Geometry.Skein.SignedMovie

noncomputable section

open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles Projection Projection.BallEvaluation
open Skein ExoticSphere.SectorClosure BallOperations

structure MatchesProjection {L : FramedLink} (r : LinkPresentation L) {X : FilteredComplex}
    (v : ClosedTangles.RealizedComplex X) :
    Prop where
  word_eq : v.word = closedWord r.linkCone.link.curve

namespace MatchesProjection
variable {L R : FramedLink} {s : LinkPresentation L} {t : LinkPresentation R}
    {X Y : FilteredComplex} {a : ClosedTangles.RealizedComplex X}
      {b : ClosedTangles.RealizedComplex Y}

theorem presentation_word_eq (k : MatchesProjection s a) : a.word = s.realization.word :=
  k.word_eq.trans s.word_eq.symm

def gradingShift (_k : MatchesProjection s a) : ℤ :=
  a.realization.shift - s.linkCone.link.curve.framingNumber

def comparison (k : MatchesProjection s a) : FilteredMap X s.complex :=
  Realizes.comparison _ _ k.presentation_word_eq

variable (k : MatchesProjection s a) (m : MatchesProjection t b) {p : ClosedMap}

variable {V : GradedSpaces} (v : LabelSystem V)

def labelEquiv : Homology X ≃ₗ[ℂ] V.Total L :=
  (Realizes.homologyEquiv _ _ k.presentation_word_eq).trans (v.presentationEquiv s).symm

theorem labelEquiv_apply (x) :
    v.presentationEquiv s (k.labelEquiv v x) = k.comparison.homologyMap x :=
  LinearEquiv.apply_symm_apply (v.presentationEquiv s) _

variable (i : MatchesProjection s (a.pair b))

open scoped TensorProduct in
def tensorLabelEquiv : Homology X ⊗[ℂ] Homology Y ≃ₗ[ℂ] V.Total L :=
  (Homology.kunnethEquiv X Y).trans (i.labelEquiv v)

def pairLabels : Homology X →ₗ[ℂ] Homology Y →ₗ[ℂ] V.Total L :=
  TensorProduct.curry (tensorLabelEquiv v i).toLinearMap

theorem pairLabels_eq (x y) :
    i.pairLabels v x y = i.labelEquiv v (Homology.pair X Y x y) := rfl

theorem pairLabels_ne_zero {x : Homology X} {y : Homology Y}
    (hx : x ≠ 0) (hy : y ≠ 0) : i.pairLabels v x y ≠ 0 :=
  fun h => Homology.pair_ne_zero hx hy ((i.labelEquiv v).injective
    ((pairLabels_eq _ i ..).symm.trans (h.trans (map_zero _).symm)))

theorem span_pairLabels {S : Submodule ℂ (V.Total L)}
    (h : ∀ j l x y, i.pairLabels v (Homology.incl _ j x) (Homology.incl _ l y) ∈ S) :
    S = ⊤ := top_unique fun x _ => by
  obtain ⟨x, rfl⟩ := (i.labelEquiv v).surjective x
  exact show x ∈ S.comap (i.labelEquiv v).toLinearMap from
    (Homology.span_pairs (X := X) (Y := Y) (S := S.comap (i.labelEquiv v).toLinearMap) h).symm ▸ Submodule.mem_top

end MatchesProjection

end

end OAI.Geometry.Skein.SignedMovie
