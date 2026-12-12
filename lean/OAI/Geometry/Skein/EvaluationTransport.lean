import OAI.Geometry.Skein.BallOperations.Hom
import OAI.Geometry.Skein.BallOperations.SplitProjection
import OAI.Geometry.Skein.EvaluationRelations
import OAI.Geometry.Skein.SignedMovie.StandardLabels

/-!
A graded change of basis transports the projected movie operations to the prescribed link label
spaces.
-/

namespace OAI.Geometry.Skein.BallOperations.Packing.Cuts

open scoped ContDiff _root_.Manifold Function _root_.Topology DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein DiskReading Axioms Substitution
open OAI.Geometry.Skein.ArityExtension (Normal DiskIsotopy negativeLink AvoidsEquator)
open EulerShift

variable {q : Axioms.Normal} {H : BallOperations} {K L R S A B C D : FramedLink}

lemma bothSides_neg {c : EmbeddedBall ℬ} (e : OnBothSides q c) : OnBothSides (-q) c :=
  fun x i => by simpa only [neg_apply,neg_lt_zero,Left.neg_pos_iff] using And.intro (e x i).2 (e x i).1

private lemma plugged_oneSide {a : UnaryDrawing A B} {d : UnaryDrawing L R} {f : UnaryDrawing D A}
    (t : SupportedOnSide q f) (p : d.ball 0 = a.ball 0) (b : OnBothSides q (d.ball 0)) :
    OnOneSide q ((plug a f).ball 0) := by
  intro x i
  rw [plug_ball, EmbeddedBall.nested_body, ←p] at i
  obtain ⟨x, i, rfl⟩ := i
  exact (b _ (Metric.ball_subset_closedBall (f.interior _ i))).1.mp (t.inputs 0 x i)

private lemma plugged_frame {d : UnaryDrawing L R} {a : UnaryDrawing A B} {n m : ℕ}
    {l : Fin n→FramedLink} {k : Fin m→FramedLink}
    {f : BallDiagram l L} {g : BallDiagram k A} (e : SideRestriction q d a)
    (p : d.ball 0 = a.ball 0) (r : OnBothSides q (d.ball 0))
    (t : ∀ x ∈ closedDisk 4, g.surface.frame x = if q x < 0 then f.surface.frame x else 0)
    (x : AmbientSpace) (i : x ∈ closedDisk 4) :
    (plug a g).surface.frame x = if q x < 0 then (plug d f).surface.frame x else 0 := by
  by_cases k : x ∈ (d.ball 0).inside
  · have v := (d.ball 0).inside_sub k
    rw [(interior_frame a g (p ▸ v)).self_of_nhds, (interior_frame d f v).self_of_nhds, ←p]
    obtain ⟨y, s, rfl⟩ := v
    have w := t y s
    split
    · rename_i c
      rw [ite_eq_left ((r y s).1.mpr c)] at w
      exact move_of_frame _ ((d.ball 0).disk_subset_source s) w
    rename_i c
    rw [ite_eq_right (mt (r y s).1.mp c)] at w
    exact (g.surface.pushforward _).frame_zero_off_support _
      (fun z => g.surface.frame_ne.mpr ((g.surface.mem_pushforward_apply _ ((d.ball 0).disk_subset_source s)).mp z) w)

  rw [(exterior_frame a g (p ▸ k)).self_of_nhds, (exterior_frame d f k).self_of_nhds]
  exact e x i (fun j => (Subsingleton.elim (0 : Fin 1) j) ▸ k)

private lemma splits_plugged {d : UnaryDrawing L R} {a : UnaryDrawing A C} {b : UnaryDrawing B D}
    (i : AvoidsPlane q d) (y : SideRestriction q d a) (z : SideRestriction (-q) d b)
    (p : d.ball 0 = a.ball 0) (v : d.ball 0 = b.ball 0) (r : OnBothSides q (d.ball 0))
    (k : RimSplit q L A B) (u : OpposedMotions q) (j m) (x : H.Label A j) (w : H.Label B m) :
    SplitsAs q (plugLabeled d ((SplitMap.binaryDrawing u k).labeledDrawing H j m x w)).list
      (plugLabeled a (parentDrawing (u.left.cylinder A u.logRadius_neg) j x)).list
      (plugLabeled b (parentDrawing (u.right.cylinder B u.logRadius_neg) m w)).list := by
  let f := SplitMap.binaryDrawing u k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Substitution.inputs]; rw [←p, ←v]; rfl
  · intro s h
    rw [List.mem_singleton.mp h]
    exact plugged_oneSide f.left_supported p r
  · intro s h
    rw [List.mem_singleton.mp h]
    exact plugged_oneSide f.right_supported v (bothSides_neg r)
  · intro x l m
    by_cases h : x ∈ (d.ball 0).inside
    swap
    · exact i x l (fun j => (Subsingleton.elim (0 : Fin 1) j) ▸ h) (by
        rw [← d.surface.frame_ne, ←(exterior_frame d f.drawing h).self_of_nhds, FramedSubmanifold.frame_ne]; exact m)
    have t := (d.ball 0).inside_sub h
    obtain ⟨x, k', rfl⟩ := t
    have m : x ∈ f.sheet.support :=
      (d.toPuncturedSurface.graftSurface_support_in f.drawing k').mp m
    rw [f.support] at m
    rcases m with a|a
    · exact ((r x k').1.mp (f.left_supported.sheet x a)).ne
    exact ((r x k').2.mp (pos_of_neg_neg (f.right_supported.sheet x a))).ne'
  · exact plugged_frame (g := f.left) (f := f.drawing) y p r (fun x _ => f.left_frame x)
  exact plugged_frame (g := f.right) (f := f.drawing) z v (bothSides_neg r) fun x _ => by
    have p := f.swap.left_frame x
    change f.right.surface.frame x = if (-f.normal) x < 0 then f.swap.drawing.surface.frame x else
      0 at p
    rw [f.swap_sheet] at p; exact p

variable (u : UnaryEvaluation H) (c : EvaluationLaws H) (e : HasEulerShift H)
include c
lemma unary_comp {d : UnaryDrawing L R} {s : IndexedFilling H L} :
    u.unary d s.list.evaluation = (plugLabeled d s).list.evaluation := by
  erw [Filling.evaluation_list, u.unary_eq]
  exact (evaluation_plug d c s).symm

include e
lemma evaluate_bothSides {d : UnaryDrawing L R} {a : UnaryDrawing A C} {b : UnaryDrawing B D}
    (i : AvoidsPlane q d) (y : SideRestriction q d a) (z : SideRestriction (-q) d b)
    (p : d.ball 0 = a.ball 0) (v : d.ball 0 = b.ball 0) (r : OnBothSides q (d.ball 0))
    (k : RimSplit q L A B) (o : RimSplit q R C D) (w w' : OpposedMotions q) (x l) :
    u.unary d (SplitMap.product H w k x l) = SplitMap.product H w' o (u.unary a x)
      (u.unary b l) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add _ _ i j => simp only [_root_.map_add,i,j,LinearMap.add_apply]
  | of j x =>
    induction l using DirectSum.induction_on with
    | zero => simp
    | add _ _ i j => simp only [_root_.map_add,i,j]
    | of m l =>
      change u.unary d (SplitMap.product _ _ _ (includeLabel H _ j x) (includeLabel H _ m l)) =
        SplitMap.product _ _ _ (u.unary a (includeLabel H _ j x)) (u.unary b (includeLabel H _ m l))
      rw [SplitMap.product_include, unary_comp u c]
      conv_rhs => rw [←(SplitMap.evaluation_cylinder w.left w.logRadius_neg c e j x).1,
        ←(SplitMap.evaluation_cylinder w.right w.logRadius_neg c e m l).1, unary_comp u c, unary_comp u c]
      exact SplitMap.evaluation_split w' o (splits_plugged i y z p v r k w j m x l) c

end

end OAI.Geometry.Skein.BallOperations.Packing.Cuts

namespace OAI.Geometry.Skein.BallOperations.Transport

open Function Set Filter Manifold.PartialDiffeomorph
open scoped ContDiff _root_.Topology _root_.Manifold DirectSum TensorProduct
noncomputable section

open Skein Khovanov SignedMovie Lee Lee.Khovanov Projection Projection.BallEvaluation EulerShift

variable (x : ClosedTangles.ClosedWord) (j : Skein.Bidegree)

def gaugeFactor := Gauge.sqrtTwo ^ j.2 * Gauge.objectFactor x

lemma gaugeFactor_ne_zero : gaugeFactor x j ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ Gauge.sqrtTwo_ne_zero) (Gauge.objectFactor_ne_zero _)

variable {P : Type} [AddCommGroup P] [Module ℂ P]

private def scaleEquiv (c : ℂ) (e : c ≠ 0) : P ≃ₗ[ℂ] P :=
  LinearEquiv.ofLinearMap (c • LinearMap.id) (c⁻¹ • LinearMap.id)
    (LinearMap.ext fun _ => (by simp [smul_smul, e]))
    (LinearMap.ext fun _ => (by simp [smul_smul, e]))

variable {f : DiagramChoice} (v : LabelSystem (gradedSpaces f))

abbrev movieData := LinkPresentation.evaluationData v.presentation

open OAI.Geometry.Skein.MovieEvaluation (MovieMaps MovieLaws chainFamily OrderedDiagram)

abbrev projectionSpaces := (movieData v).linkHomology

abbrev movieMaps := (movieData v).evaluation

abbrev projectedOperations : MovieEvaluation.ComplexFamily.Operations (projectionSpaces v) :=
  (movieMaps v).operations (movieData v).satisfies_laws Movie.EventMaps.standard
    Movie.EventMaps.correct

abbrev projectedData :=
  MovieEvaluation.ComplexFamily.ballOperations (projectionSpaces v) (projectedOperations v)

lemma projected_laws : DiskReading.EvaluationLaws (projectedData v) :=
  (movieMaps v).evaluationLaws ..

lemma projected_spans : BallSplitting.SplitFillingsSpan (projectedData v) :=
  (movieMaps v).splitFillingsSpan (movieData v).satisfies_laws Movie.EventMaps.standard
    Movie.EventMaps.correct (movieData v).splits

variable {K L R : FramedLink}

def gradedEquiv (L : FramedLink) (j : Skein.Bidegree) :
    (projectedData v).Label L j ≃ₗ[ℂ] (gradedSpaces f).Component L j :=
  (scaleEquiv (gaugeFactor (v.presentation L).realization.word j) (gaugeFactor_ne_zero _ _)).trans
    (v.pieceEquiv L j).symm

lemma gradedEquiv_apply (t) :
    v.pieceEquiv L j (gradedEquiv v L j t) = gaugeFactor (v.presentation L).realization.word j •
      t :=
  LinearEquiv.apply_symm_apply _ _

lemma gradedEquiv_symm_apply (x) :
    (gradedEquiv v L j).symm x = (gaugeFactor (v.presentation L).realization.word j)⁻¹ •
      v.pieceEquiv L j x := rfl

lemma adjustedRimMap {d : LinkEquiv L R} (h : MovieEvaluation.RealizableReparam d) :
    (v.presentation L).RepresentsBoundary (v.presentation R) d h
      (Gauge.normalize (v.presentation L).realization.word (v.presentation R).realization.word
          (FilteredMap.evaluate ((movieMaps v).reparam d h))) := by
  obtain ⟨p, k, i⟩ := (movieData v).rimMap_spec d h
  exact ⟨p, k, _, i, rfl⟩

lemma adjustedRimMap_apply {d : LinkEquiv L R} (h : MovieEvaluation.RealizableReparam d)
    (i : Skein.Bidegree) (x : (projectionSpaces v).Homology L i) :
    (FilteredMap.evaluate ((movieMaps v).reparam d h)).homologyMap (Homology.incl _ i x) =
      Homology.incl _ i ((projectedOperations v).reparam d i x) := by
  let a := FilteredMap.evaluate ((movieMaps v).reparam d h)
  rw [FilteredMap.homologyMap_incl]; apply Homology.congr_incl
  · change i+ quantumShift a.shift = i
    rw [show a.shift = 0 from (movieData v).satisfies_laws.reparam_degree d h]; exact add_zero _
  exact ((movieMaps v).coe_mapReparam (movieData v).satisfies_laws Movie.EventMaps.standard
      Movie.EventMaps.correct d h i x).symm

lemma include_reparam {d : LinkEquiv L R} (h : MovieEvaluation.RealizableReparam d)
    (i : Skein.Bidegree) (x) :
    v.boundaryMap d ((gradedSpaces f).includeComponent _ _ (gradedEquiv v L i x)) =
      (gradedSpaces f).includeComponent _ _ (gradedEquiv v R i
        ((projectedOperations v).reparam d i x)) := by
  apply (v.homologyEquiv R).injective
  erw [v.homologyEquiv_boundaryMap h, FilteredMap.homologyMap_eq
      (((v.presentation L).represents_boundaryMap (v.presentation R) d h).homotopic
        (adjustedRimMap v h)),
    Gauge.normalize, FilteredMap.homologyMap_scale, v.homologyEquiv_incl, v.homologyEquiv_incl, gradedEquiv_apply, gradedEquiv_apply]
  erw [LinearMap.smul_apply, _root_.map_smul (Homology.incl (_) i), _root_.map_smul, _root_.map_smul (Homology.incl (_) i), adjustedRimMap_apply, smul_smul]; congr 1

  unfold Gauge.scalar gaugeFactor
  erw [show (FilteredMap.evaluate ((movieMaps v).reparam d h)).shift =
      0 from (movieData v).satisfies_laws.reparam_degree d h, zpow_zero]
  field_simp [Gauge.objectFactor_ne_zero]

lemma conjugate_reparam (d : LinkEquiv L R) j x :
    gradedEquiv v R j ((projectedOperations v).reparam d j x) = v.boundaryAction.gradedReparam d j
      (gradedEquiv v L j x) := by
  apply (gradedSpaces f).include_injective R j
  rw [v.boundaryAction.include_gradedReparam]
  by_cases h : MovieEvaluation.RealizableReparam d
  · exact (include_reparam v h ..).symm
  change (gradedSpaces f).includeComponent _ _ (gradedEquiv v R j ((movieMaps v).mapReparam
        (movieData v).satisfies_laws Movie.EventMaps.standard Movie.EventMaps.correct d j x)) =
    (v.boundaryMap d) _
  rw [LabelSystem.boundaryMap, dite_eq_right h]; unfold MovieEvaluation.MovieMaps.mapReparam; erw [dite_eq_right h]; simp; erw [map_zero (gradedEquiv v R j), map_zero]

-- Transport now, includes unary/nullary and all arities.
def operations : DiagramChoice.BallOperations f where
  enclose {_ l L} d i := (gradedEquiv v L (DiagramChoice.ordinaryGrade d i)).toLinearMap.compMultilinearMap
    (((projectedOperations v).enclose d i).compLinearMap (fun k => (gradedEquiv v (l k) (i k)).symm.toLinearMap))
  reparam := v.boundaryAction.gradedReparam
  reparam_refl := v.boundaryAction.gradedReparam_id

lemma enclose_apply {n} {l : Fin n → FramedLink} (d : BallDiagram l K) (j : Fin n → Skein.Bidegree)
    (x) :
    (operations v).enclose d j x = gradedEquiv v K _ ((projectedOperations v).enclose d j
        (fun t => (gradedEquiv v (l t) (j t)).symm (x t))) := rfl

lemma enclose_gradedEquiv {n} {l : Fin n → FramedLink} (d : BallDiagram l K)
    (j : Fin n → Skein.Bidegree) (x : (projectedData v).Labels l j) :
    (operations v).enclose d j (fun t => gradedEquiv v (l t) (j t) (x t)) =
      gradedEquiv v K _ ((projectedOperations v).enclose d j x) := by
  rw [enclose_apply]; simp

end

end OAI.Geometry.Skein.BallOperations.Transport

namespace OAI.Geometry.Skein.BallOperations.Transport

open Function Set Filter Manifold.PartialDiffeomorph
open scoped ContDiff _root_.Topology _root_.Manifold DirectSum TensorProduct
noncomputable section

open Skein Khovanov SignedMovie Lee Lee.Khovanov Projection Projection.BallEvaluation EulerShift

variable {f : DiagramChoice} (v : LabelSystem (gradedSpaces f))

abbrev ballData := f.labels (operations v)

def forward : BallOperations.Hom (projectedData v) (ballData v) where
  map L j := (gradedEquiv v L j).toLinearMap
  shift_eq _ := rfl
  map_reparam := conjugate_reparam v
  map_enclose d j x := heq_of_eq (enclose_gradedEquiv v d j x).symm

def backward : BallOperations.Hom (ballData v) (projectedData v) where
  map L j := (gradedEquiv v L j).symm.toLinearMap
  shift_eq _ := rfl
  map_reparam {L R} d j x := by
    apply (gradedEquiv v R j).injective
    obtain ⟨x, h⟩ := (gradedEquiv v L j).surjective x
    subst h
    change gradedEquiv v R j ((gradedEquiv v R j).symm _) =
       gradedEquiv v R j ((projectedOperations v).reparam d j ((gradedEquiv v L j).symm (gradedEquiv v L j x)))
    erw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, conjugate_reparam]; rfl
  map_enclose {n l L} d j x := by
    apply heq_of_eq
    change (gradedEquiv v L _).symm ((operations v).enclose d j x) = _
    erw [enclose_apply]; exact LinearEquiv.symm_apply_apply ..

lemma forward_backward (L j x) : (forward v).map L j ((backward v).map L j x) = x :=
  LinearEquiv.apply_symm_apply ..

lemma evaluationLaws : DiskReading.EvaluationLaws (ballData v) :=
  (backward v).pullEvaluationLaws (projected_laws v) fun _ => LeftInverse.injective
    (g:=⇑((forward v).mapFiber _))
    (LinearMap.congr_fun ((backward v).mapFiber_leftInverse (forward v) (forward_backward v _)))

open BallSplitting

lemma spansBySplits : SplitFillingsSpan (ballData v) := by
  intro q L p x
  let W := Submodule.span ℂ { x | ∃ t : DiskReading.IndexedFilling (ballData v) L, FillingAvoidsHyperplane (ballData v) q t ∧ x=t.list.evaluation }
  let C := (backward v).mapFiber L
  let D := (forward v).mapFiber L
  have h : Submodule.span ℂ { x | ∃ t : DiskReading.IndexedFilling (projectedData v) L, FillingAvoidsHyperplane (projectedData v) q t ∧ x=t.list.evaluation } ≤ W.comap D := by
    rw [Submodule.span_le]
    rintro _ ⟨t, y, rfl⟩
    exact Submodule.subset_span ⟨(forward v).mapIndexedFilling t, y, by rw [←(forward v).mapFilling_list]; exact (forward v).map_evaluation _⟩
  refine ((show D (C x) = x from LinearMap.congr_fun ((backward v).mapFiber_leftInverse (forward v)
          (forward_backward v _)) x) ▸
    show D (C x) ∈ W from h (projected_spans v q L p (C x)))

end

end OAI.Geometry.Skein.BallOperations.Transport

namespace OAI.Geometry.Skein.BallOperations.Transport

open Function Set Filter Manifold.PartialDiffeomorph
open scoped ContDiff _root_.Topology _root_.Manifold DirectSum TensorProduct
noncomputable section

open Skein Khovanov SignedMovie Lee Lee.Khovanov Projection Projection.BallEvaluation EulerShift
open OAI.Geometry.Skein.MovieEvaluation (MovieMaps chainFamily OrderedDiagram)
open Lee.Khovanov.ClosedTangles

variable {f : DiagramChoice} (v : LabelSystem (gradedSpaces f))

namespace Projection

variable {n : ℕ} {l : Fin n→ FramedLink} {K : FramedLink}

/-- Based tensor product of complexes (keeps a final unit, even in arity 1). -/
abbrev inputBlock (F : Fin n→FramedLink) :=
  tensorList (MovieEvaluation.chainFamily (projectionSpaces v)) (List.ofFn F)

variable (d : BallDiagram l K)

def movieMap := FilteredMap.evaluate ((movieMaps v).ball (MovieEvaluation.toDiagram d))

def adjustedMap :=
  Gauge.normalize ((movieData v).inputRepresentatives (List.ofFn l)).word
    (v.presentation K).realization.word (movieMap v d)

def Projects (x : FilteredMap (inputBlock v l) (MovieEvaluation.chainFamily (projectionSpaces v) K)) : Prop :=
  ∃ p, RepresentsMap (v.presentation K).cone ((movieData v).inputBalls (List.ofFn l)
      (List.ofFn d.ball)) d.surface p ∧
    SignedMovie.Realizes ((movieData v).inputRepresentatives (List.ofFn l))
      (v.presentation K).realization p x

theorem movieMap_degree : (movieMap v d).shift = ballShift d :=
  (movieData v).satisfies_laws.ball_degree d

theorem projects_adjustedMap : Projects v d (adjustedMap v d) := by
  obtain ⟨p, w, i⟩ := (movieData v).sheetMap_spec (MovieEvaluation.toDiagram d)
  exact ⟨p, w, _, i, rfl⟩

theorem unique {x y} (u : Projects v d x) (w : Projects v d y) : x≈y := by
  obtain ⟨p, u, h⟩ := u; obtain ⟨r, l, n⟩ := w
  exact SignedMovie.Realizes.homotopic h n (u.unique ((movieData v).validSheet
        (MovieEvaluation.toDiagram d)) l)

variable (p : Fin n→ Skein.Bidegree)

private theorem gaugeRatio_prod {I : List FramedLink} :
    Gauge.objectFactor ((movieData v).inputRepresentatives I).word =
    (I.map (fun x => Gauge.objectFactor (v.presentation x).realization.word)).prod := by
  induction I with
  | nil => exact Gauge.objectFactor_empty
  | cons x xs ih => exact (Gauge.objectFactor_append (v.presentation x).realization.word ((movieData v).inputRepresentatives xs).word).trans (congrArg (_*·) ih)

lemma gaugeRatio_eq :
    Gauge.scalar ((movieData v).inputRepresentatives (List.ofFn l)).word
      (v.presentation K).realization.word (movieMap v d).shift =
    gaugeFactor (v.presentation K).realization.word (outputDegree p (ballShift d)) * ∏ i,
      (gaugeFactor (v.presentation (l i)).realization.word (p i))⁻¹ := by
  have t :
      ∀ k : Finset (Fin n), Gauge.sqrtTwo ^ (∑ i ∈ k, (p i).2) = ∏ i ∈ k,
        Gauge.sqrtTwo ^ (p i).2 := by
    classical
    intro k; induction k using Finset.induction_on with
    | empty => simp
    | insert i u h ih => rw [Finset.sum_insert h,Finset.prod_insert h,zpow_add₀ Gauge.sqrtTwo_ne_zero,ih]
  have i : Gauge.sqrtTwo ^ (∑ i, (p i).2) ≠ 0 := zpow_ne_zero _ Gauge.sqrtTwo_ne_zero
  simp only [Gauge.scalar, gaugeFactor, gaugeRatio_prod, List.map_ofFn, List.prod_ofFn,
      Function.comp_apply,
    movieMap_degree, outputDegree, Prod.snd_add, Prod.snd_sum, Finset.prod_inv_distrib, Finset.prod_mul_distrib,
    ←t, zpow_add₀ Gauge.sqrtTwo_ne_zero, mul_inv_rev]
  field_simp [i]

set_option backward.isDefEq.respectTransparency false in
lemma projected_enclose {w : CycleList (MovieEvaluation.chainFamily (projectionSpaces v)) (List.ofFn l)}
    (x : ∀ i : Fin n, HomologyPiece ((v.presentation (l i)).complex) (p i))
    (j : w.entries = CycleList.ofFamily (f := MovieEvaluation.chainFamily (projectionSpaces v)) (b := l)
        (j := p) x) :
    (movieMap v d).homologyMap (Homology.cycleClass w.grade w.tensorVector w.isCycle) =
      Homology.incl _ (outputDegree p (ballShift d)) ((projectedOperations v).enclose d p x) := by
  have h : w.grade= ∑ i,p i := by rw [←w.sum_degrees,j,CycleList.ofFamily,List.map_ofFn,List.sum_ofFn]; rfl
  rw [FilteredMap.homologyMap_cycleClass]; apply Homology.congr_incl
  · rw [h, movieMap_degree v d]; rfl
  have a0 :=
    CycleList.entries_chooseCycles (f := MovieEvaluation.chainFamily (projectionSpaces v))
      (fun i => MovieEvaluation.MovieMaps.homologyEquiv (projectionSpaces v) (l i) (p i) (x i))
  refine Eq.trans ?_ ((movieMaps v).coe_enclose (movieData v).satisfies_laws
      Movie.EventMaps.standard Movie.EventMaps.correct d p x).symm
  have i : _ :=
    (CycleList.eq_class (f := MovieEvaluation.chainFamily (projectionSpaces v)) (j.trans (show _ = _ from a0.symm)))
  change (movieMap v d).isFilteredMap.map ((inputBlock v l).cls w.tensorVector) =
    (movieMap v d).isFilteredMap.map _
  exact congrArg _ i

variable (x : ∀ i, (gradedSpaces f).Component (l i) (p i))
  {w : CycleList (MovieEvaluation.chainFamily (projectionSpaces v)) (List.ofFn l)}

def Represents (w : CycleList (MovieEvaluation.chainFamily (projectionSpaces v)) (List.ofFn l)) :=
  w.entries = CycleList.ofFamily (f := MovieEvaluation.chainFamily (projectionSpaces v)) (b := l) (j := p)
    (fun i => v.pieceEquiv (l i) (p i) (x i))

def input : CycleList (MovieEvaluation.chainFamily (projectionSpaces v)) (List.ofFn l) :=
  CycleList.chooseCycles (f := MovieEvaluation.chainFamily (projectionSpaces v)) (b := l) (j := p)
    (fun i => v.pieceEquiv (l i) (p i) (x i))

theorem represents_input : Represents v p x (input v p x) :=
  CycleList.entries_chooseCycles (f := MovieEvaluation.chainFamily (projectionSpaces v)) _

theorem enclose_eq {u} (j : Represents v p x w) (i : Projects v d u) :
    v.homologyEquiv K ((gradedSpaces f).includeComponent K _ ((operations v).enclose d p x)) =
      u.homologyMap (Homology.cycleClass w.grade w.tensorVector w.isCycle) := by
  rw [FilteredMap.homologyMap_eq (unique v d i (projects_adjustedMap v d)), adjustedMap,
      Gauge.normalize, FilteredMap.homologyMap_scale,
    LinearMap.smul_apply]
  erw [v.homologyEquiv_incl, enclose_apply, gradedEquiv_apply, projected_enclose v d p
      (fun i => v.pieceEquiv _ _ (x i)) j]
  -- Linear extraction of the gauge & rewrite.
  let Q : ∀ i, (projectedData v).Label (l i) (p i) := fun i => v.pieceEquiv _ _ (x i)
  let A := fun i => (gaugeFactor (v.presentation (l i)).realization.word (p i))⁻¹
  have c' : (projectedOperations v).enclose d p (fun i => (gradedEquiv v (l i) (p i)).symm (x i)) =
      (∏ i, A i) • (projectedOperations v).enclose d p Q :=
    (MultilinearMap.map_smul_univ _ A Q)
  rw [c', gaugeRatio_eq v d p]
  erw [_root_.map_smul, _root_.map_smul, smul_smul]; rfl

end Projection

end

end OAI.Geometry.Skein.BallOperations.Transport

namespace OAI.Geometry.Skein.BallOperations.Transport

open Function Set Filter Manifold.PartialDiffeomorph
open scoped ContDiff _root_.Topology _root_.Manifold DirectSum TensorProduct
noncomputable section

open Skein Khovanov SignedMovie Lee Lee.Khovanov Projection Projection.BallEvaluation EulerShift
open OAI.Geometry.Skein.MovieEvaluation (MovieMaps OrderedDiagram chainFamily)
open Lee.Khovanov.ClosedTangles

variable {f : DiagramChoice} (v : LabelSystem (gradedSpaces f)) {L K : FramedLink}
namespace Projection

variable (d : UnaryDrawing L K) (i : Skein.Bidegree)
open Lee.BasedTangle Lee.Diagram

def layoutMap (X) := FilteredMap.evaluate (.layout (FilteredComplex.BasisIso.right X))

lemma layoutMap_spec {X} (s : ClosedTangles.RealizedComplex X) :
    SignedMovie.Realizes (s.pair .vacuum) s (.identity (s.pair .vacuum).word) (layoutMap X) := by
  refine ⟨_, (Realizes.right s).1, ?_⟩
  unfold Gauge.normalize
  have g : Gauge.scalar (s.pair .vacuum).word s.word (0 : ℤ) = 1 :=
    (congrArg (Gauge.scalar · s.word 0) (Word.cat_nil s.word)).trans (Gauge.scalar_self _)
  rw [show (FilteredMap.evaluate _).shift = 0 from rfl, g, FilteredMap.scale_one]; rfl

lemma projects_unary {u} (a : LinkPresentation.RepresentsUnary (v.presentation L)
      (v.presentation K) d u) :
    Projects v d ((layoutMap ((v.presentation L).complex)).thenMap u) := by
  obtain ⟨p, h, j⟩ := a
  have t := (layoutMap_spec (v.presentation L).realization).comp j
  rw [show MovieMap.vcomp _ p = p from ?_] at t
  · exact ⟨p, h, t⟩
  rw [show ((v.presentation L).realization.pair .vacuum).word =
      (v.presentation L).realization.word from Word.cat_nil _, ←j.endpoints.1,
      MovieMap.identity_comp]

lemma projects_nullary {d : NullaryDrawing K} {u} (a : LinkPresentation.RepresentsNullary
      (v.presentation K) d u) :
    Projects v d u := a

lemma shift_input (x : CycleInput (MovieEvaluation.chainFamily (projectionSpaces v)) L) :
    let p : CycleList (MovieEvaluation.chainFamily (projectionSpaces v)) [L] := .cons x .nil
    (layoutMap ((v.presentation L).complex)).homologyMap
      (Homology.cycleClass p.grade p.tensorVector p.isCycle) =
      Homology.cycleClass x.degree x.vector x.isCycle := by
  intro p
  erw [FilteredMap.homologyMap_cycleClass]
  apply Homology.congr_incl
  · change x.degree + 0 + Khovanov.quantumShift 0 = _; simp
  exact congrArg (FilteredComplex.cls _) (FilteredComplex.BasisIso.right_pair _ x.vector)

lemma unary_eq (x : f.labelGroup L i) :
    let s := Substitution.parentDrawing (H := ballData v) d i (x : (ballData v).Label L i)
    v.unaryMap d ((gradedSpaces f).includeComponent L i x) = s.list.evaluation := by
  intro s
  let P := MovieEvaluation.chainFamily (projectionSpaces v) L; let t := P.cycleRep i (v.pieceEquiv L i x)
  let y : CycleInput (MovieEvaluation.chainFamily (projectionSpaces v)) L := ⟨i, t, P.isCycle_cycleRep ..⟩
  let p :
      CycleList (MovieEvaluation.chainFamily (projectionSpaces v)) (List.ofFn (fun _ : Fin 1 => L)) := .cons y .nil
  let u := (v.presentation L).unaryMap (v.presentation K) d
  have s' : y.homologyClass = v.pieceEquiv L i x := Subtype.ext (P.cycleRep_class ..)
  have t' : Represents v (fun _ : Fin 1 => i) (fun _ : Fin 1 => x) p := by
    change [Entry.mk L y.entry] = [Entry.mk L ⟨i, v.pieceEquiv L i x⟩]; rw [CycleInput.entry, s']
  apply (v.homologyEquiv K).injective
  rw [v.homologyEquiv_unaryMap, v.homologyEquiv_incl, DiskReading.Filling.evaluation_list]
  change _ = v.homologyEquiv K ((gradedSpaces f).includeComponent _ _
      ((operations v).enclose d (fun _ => i) (fun _ => x)))
  rw [enclose_eq v d _ _ t' (projects_unary v d ((v.presentation L).represents_unaryMap ..))]

  have e : Homology.incl _ i (v.pieceEquiv L i x) =
      (layoutMap (v.presentation L).complex).homologyMap (Homology.cycleClass p.grade p.tensorVector p.isCycle) := by
    refine Eq.trans ?_ (shift_input v y).symm

    exact Homology.congr_incl rfl (Eq.symm (congrArg Subtype.val s'))
  exact (congrArg u.homologyMap e).trans ((LinearMap.congr_fun (FilteredMap.homologyMap_thenMap
          (layoutMap ((v.presentation L).complex)) u)
     (Homology.cycleClass p.grade p.tensorVector p.isCycle)).symm)

lemma nullary_eq {d : NullaryDrawing K} :
    v.nullaryValue d = (LowArityDrawing.labeledNullary d (ballData v)).list.evaluation := by
  apply (v.homologyEquiv K).injective
  rw [LabelSystem.homologyEquiv_nullaryValue, DiskReading.Filling.evaluation_list]
  let y := LowArityDrawing.labeledNullary d (ballData v)
  have t : Represents v (l := Diagram.vacuumLinks) y.deg y.labels .nil := rfl
  exact (enclose_eq v d _ _ t (projects_nullary v ((v.presentation K).represents_nullaryMap
          d))).symm

end Projection

def unary : Packing.Cuts.UnaryEvaluation (ballData v) :=
  ⟨v.unaryMap, v.nullaryValue, Projection.unary_eq v, fun _ => Projection.nullary_eq v⟩

end

end OAI.Geometry.Skein.BallOperations.Transport

namespace OAI.Geometry.Skein.BallOperations.Transport

open Function Set Filter Manifold.PartialDiffeomorph
open scoped ContDiff _root_.Topology _root_.Manifold DirectSum TensorProduct
noncomputable section

open Skein Khovanov SignedMovie Lee Lee.Khovanov Projection Projection.BallEvaluation EulerShift
open OAI.Geometry.Skein.ArityExtension (Normal DiskIsotopy negativeLink AvoidsEquator avoidsEquator_neg)
open Axioms Packing

variable {f : DiagramChoice} (v : LabelSystem (gradedSpaces f)) {L K : FramedLink}

theorem finiteDimensional (L) : FiniteDimensional ℂ ((gradedSpaces f).Total L) :=
  inferInstanceAs (Module.Finite ℂ (f L).normalizedCube.totalHomology)

def splitProduct (e : VacuumNormalization.Normalized f (operations v)) :
    SplitProduct (gradedSpaces f) :=
  Kunneth.splitProduct (evaluationLaws v) (f.euler (operations v))
    (VacuumNormalization.goodVacuum _ _ e) (spansBySplits v)
    (fun L => finiteDimensional L) (fun _ _ _ _ h => PlanarSplit.exists_tensorEquiv v h)

variable (e : VacuumNormalization.Normalized f (operations v)) {q : Axioms.Normal}

lemma splitProduct_eq (h : AvoidsEquator q L) (s : q ≠ 0) :
    (splitProduct v e).product q L = SplitMap.product (ballData v) (opposedMotions s)
      (Kunneth.rimSplit s h) :=
  Kunneth.product_eq (evaluationLaws v) (f.euler (operations v)) _ h s

def lowArityOperations : LowArityOperations (gradedSpaces f) where
  toRimMaps := v.boundaryAction
  toSplitProduct := splitProduct v e
  unaryMap := v.unaryMap
  nullaryValue := v.nullaryValue
  unary_graded := v.homogeneous_unaryMap
  nullary_graded := v.homogeneous_nullaryValue
  unary_natural := v.unary_naturality
  nullary_natural := v.nullary_naturality
  unit d t _ := v.unaryMap_cylinder d t
  unary_comp := v.unaryMap_comp
  unary_nullary_comp := v.nullaryValue_plug
  split_unary {L R} q d a b h s t g u w z y i x r := by
    rw [splitProduct_eq v e t h, splitProduct_eq v e s h]
    exact Cuts.evaluate_bothSides (d := d) (a := a) (b := b) (unary v) (evaluationLaws v)
      (f.euler (operations v))
      g w z y i u _ _ _ _ x r
  split_left {L R} q d a b h s g w t u y x := by
    rw [splitProduct_eq v e s h]
    exact Cuts.evaluate_left (unary v) (evaluationLaws v) (opposedMotions h) _ g w t u y x
  split_right {L R} q d a b h s g w t u y x := by
    rw [splitProduct_eq v e s h]
    exact Cuts.evaluate_right (unary v) (evaluationLaws v) (f.euler (operations v))
      (opposedMotions h) _ g w u t y x
  split_nullary {R} q d a b h s x y z := by
    rw [splitProduct_eq v e s h]
    exact Cuts.evaluate_nullary (unary v) (evaluationLaws v) (opposedMotions h) _ x y z

open OAI.Geometry.Skein.FramedLink (empty)

lemma unit_eq (f : DiagramChoice) :
    EmptyBoundary.unitClass (L := empty) rfl f = EmptyLink.unitClass (f empty) := by
  apply congrArg (f empty).normalizedCube.toClass
  apply Subtype.ext; funext x
  change 1 = NormalizedCube.basis _ _ x
  simp [NormalizedCube.basis, Subsingleton.elim (EmptyLink.emptyState _) x]

lemma unit_compatible (f : DiagramChoice) :
    VacuumNormalization.Normalized f (operations (labelSystem (complexPresentations f))) := by
  let v := labelSystem (complexPresentations f)
  let d :=
    DiskReading.IndexedFilling.mk (H := ballData v) 0 Diagram.vacuumLinks 0
      BallOperations.emptyDiagram (Diagram.vacuumVal (ballData v))
  have eq :
      (LowArityDrawing.labeledNullary BallOperations.emptyDiagram (ballData v)).list = d.list :=
    InHalfBall.script_ext _ _ rfl rfl
  apply heq_of_incl (L := empty) (V := gradedSpaces f) VacuumNormalization.ordinaryGrade_empty
  change DiskReading.includeLabel (ballData v) empty d.degree
    ((ballData v).enclose d.ball d.deg d.labels) = _
  rw [← DiskReading.Filling.evaluation_list]
  rw [←eq, ←Projection.nullary_eq]
  have i := EmptyBoundary.label_eq_smul (L := empty) rfl f
    (EmptyBoundary.hasValue_empty (d := BallOperations.emptyDiagram) rfl (by simp [BallOperations.emptyDiagram, ballSurface, Diagram.empty, PuncturedSurface.exteriorSurface, Diagram.closedSheet, FramedSubmanifold.empty]))
  unfold EmptyBoundary.unitLabel at i; erw [unit_eq] at i; exact i.trans (one_smul ℂ ((gradedSpaces f).includeComponent empty 0 (EmptyLink.unitClass (f empty))))

end

end OAI.Geometry.Skein.BallOperations.Transport

/-! State exactly what the reconstructed model does in terms of our geometric movie operations,
including agreement on bidegree. No need for an assumption of a uniquely extending higher
functor. -/

namespace OAI.Geometry.Skein.BallOperations.Transport

open Function Set Filter Manifold.PartialDiffeomorph
open scoped ContDiff _root_.Topology _root_.Manifold DirectSum TensorProduct
noncomputable section

open Skein Khovanov SignedMovie Lee Lee.Khovanov Projection Projection.BallEvaluation EulerShift
open OAI.Geometry.Skein.ArityExtension (Normal DiskIsotopy negativeLink AvoidsEquator avoidsEquator_neg EvaluationChange)
open Axioms Packing

variable {f : DiagramChoice} (v : LabelSystem (gradedSpaces f))
  (e : VacuumNormalization.Normalized f (operations v))
    {L K : FramedLink} {q : Axioms.Normal}

def extension : ArityExtension.EvaluationChange (lowArityOperations v e).unaryData := ⟨(operations v).enclose⟩

theorem retains_nullary (d : NullaryDrawing K) p x :
    (operations v).enclose d p x = (lowArityOperations v e).unaryData.enclose d p x := by
  apply (gradedSpaces f).include_injective K (outputDegree p (ballShift d)); erw [(lowArityOperations v e).nullary_apply d p x]
  let y : DiskReading.IndexedFilling (ballData v) K := ⟨0, Diagram.vacuumLinks, p, d, x⟩
  have g : (LowArityDrawing.labeledNullary d (ballData v)).list = y.list :=
    InHalfBall.script_ext _ _ rfl rfl
  exact (DiskReading.Filling.evaluation_list y).symm.trans
    ((congrArg DiskReading.Filling.evaluation g.symm).trans
    (Projection.nullary_eq v).symm)

theorem retains_unary (d : UnaryDrawing L K) p x :
    (operations v).enclose d p x = (lowArityOperations v e).unaryData.enclose d p x := by
  let i : Bidegree := p 0
  obtain ⟨i, rfl⟩ : ∃ i, p = fun (_ : Fin 1) => i :=
    ⟨i, funext fun _ => congrArg p (Subsingleton.elim _ _)⟩
  obtain ⟨x, rfl⟩ : ∃ y : (gradedSpaces f).Component L i, x = fun (_ : Fin 1) => y := ⟨x 0, funext fun k => by fin_cases k; rfl⟩
  apply (gradedSpaces f).include_injective K _
  let y := Substitution.parentDrawing (H := ballData v) d i x
  refine (DiskReading.Filling.evaluation_list y).symm.trans
    ((Projection.unary_eq v d i x).symm.trans ?_)
  exact ((lowArityOperations v e).unary_apply d (fun _ => i) (fun _ => x)).symm

lemma retains : (extension v e).AgreesUpTo 1 := by
  intro n l k d j p
  have h : n=0 ∨ n=1 := by omega
  rcases h with rfl|rfl
  · obtain rfl : l = Diagram.vacuumLinks := Subsingleton.elim ..
    exact MultilinearMap.ext fun _ => retains_nullary ..
  obtain ⟨L, h⟩ : ∃ L, l = fun (_ : Fin 1) => L := ⟨l 0, Axioms.LowArityOperations.fin_one_const l⟩
  subst h; exact MultilinearMap.ext fun _ => retains_unary ..

theorem split_low
    {d : DiskReading.Filling (extension v e).ballOperations K}
    {a : DiskReading.Filling (extension v e).ballOperations (ArityExtension.negativeLink q K)}
    {b : DiskReading.Filling (extension v e).ballOperations (ArityExtension.negativeLink (-q) K)} {p r}
    (h : SplitPair d q a b p r) : d.evaluation = (lowArityOperations v e).product q K a.evaluation
      b.evaluation := by
  have v' : SplitsAs q d a b :=
    ⟨by rw [h.inputs,h.left_input,h.right_input]; rfl,
      fun l i => (List.mem_singleton.mp (h.left_input ▸ i)) ▸ h.left,
      fun l i => (List.mem_singleton.mp (h.right_input ▸ i)) ▸ h.right, h.avoidsPlane, h.left_frame, h.right_frame⟩
  have y : q ≠ 0 := fun p' => by
    have z := h.left _ (p.port.center_body DiskReading.ℬ)
    rw [p', zero_apply] at z
    exact lt_irrefl _ z
  have g := OrderedCut.splits (s := d) ⟨v'.inputs, v'.left, v'.right, v'.avoidsPlane⟩
  change _ = (splitProduct v e).product q K _ _
  rw [splitProduct_eq v e g y]
  exact SplitMap.evaluation_split (opposedMotions y) (Kunneth.rimSplit y g) (H := ballData v) v'
    (evaluationLaws v)

theorem validExtension : (lowArityOperations v e).ValidExtension (extension v e) :=
  ⟨⟨retains v e, split_low v e⟩, evaluationLaws v, spansBySplits v⟩

lemma enclose_eq {n} {l : Fin n→ FramedLink} (d : BallDiagram l K) (j) :
    (lowArityOperations v e).operations.enclose d j = (operations v).enclose d j := by
  let r := lowArityOperations v e
  exact MultilinearMap.ext (fun x =>
    ((generates_all r).computes_iff r.validExtension).mp (((generates_all r).computes_iff (validExtension v e)).mpr (rfl : _ = _)))

lemma operations_eq : (lowArityOperations v e).operations = operations v := by
  let g := (lowArityOperations v e).operations
  have h {u p : DiagramChoice.BallOperations f} (i : @DiagramChoice.BallOperations.enclose f
        u=@DiagramChoice.BallOperations.enclose f p)
      (s : @DiagramChoice.BallOperations.reparam f u=@DiagramChoice.BallOperations.reparam f p) : u=p := by cases u; cases p; cases i; cases s; rfl
  apply h
  · funext n l K d j; exact enclose_eq ..
  rfl

end

end OAI.Geometry.Skein.BallOperations.Transport

namespace OAI.Geometry.Skein.Khovanov.SignedOperations

open Function Set Filter Manifold.PartialDiffeomorph
open scoped ContDiff _root_.Topology _root_.Manifold DirectSum TensorProduct
noncomputable section

open Skein Khovanov EulerShift BallOperations
open BallOperations.Axioms BallOperations.Packing

abbrev diagrams : DiagramChoice := Diagram.chooseDiagram

abbrev model := Transport.operations SignedMovie.standardLabels

lemma model_normalized : VacuumNormalization.Normalized diagrams model :=
  Transport.unit_compatible diagrams

def movieData : DiagramOperations.MovieData :=
  Transport.lowArityOperations SignedMovie.standardLabels model_normalized

abbrev operations : DiagramChoice.BallOperations diagrams := DiagramOperations.reconstruct movieData

abbrev ballOperations : BallOperations := DiagramOperations.ballOperations movieData

variable {q : Normal} {L K A B : FramedLink}

theorem nullary_eq (u : NullaryDrawing K) :
    movieData.nullaryValue u = SignedMovie.nullaryValue u := rfl

theorem operations_eq_model : operations = model :=
  Transport.operations_eq SignedMovie.standardLabels model_normalized

end

end OAI.Geometry.Skein.Khovanov.SignedOperations
