import OAI.Geometry.Skein.EvaluationRelations
import OAI.Geometry.Skein.SignedMovie.StandardLabels
import OAI.Geometry.Skein.TangleMovie.ClosedWord
import OAI.Geometry.Skein.TangleMovie.Composition
import OAI.Geometry.Skein.TangleMovie.SplitLink

/-!
The ordinary ball operation agrees with the closed-word movie map on labeled inputs, including the
empty input. The comparison uses the sum of the input framing shifts.
-/

/-! ## Vacuum test *inside* the closed ball -/

namespace OAI.Geometry.Skein.TangleMovie.NormalizedEvaluation

noncomputable section
open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles Projection Projection.BallEvaluation
open Skein MovieEvaluation BallOperations
open _root_.OAI.Geometry.Skein.DiskReading (Filling IndexedFilling includeLabel Slot EvaluationLaws)
open SignedMovie

open Khovanov Khovanov.EmptyLink
open _root_.OAI.Geometry.Skein.FramedLink (empty)
open _root_.OAI.Geometry.Skein.EulerShift (ballSurface)

lemma emptyLink_hasEmptySupport : EmptyBoundary.IsEmptyLink empty := rfl

lemma unitLabel_eq (F : DiagramChoice) :
    EmptyBoundary.unitLabel emptyLink_hasEmptySupport F = unitLabel F := by
  let c := F empty
  suffices t :
      EmptyBoundary.unitClass emptyLink_hasEmptySupport F = unitClass c from congrArg
        ((gradedSpaces F).includeComponent empty 0) t
  unfold EmptyBoundary.unitClass unitClass
  change c.normalizedCube.toClass _ = c.normalizedCube.toClass _
  congr 1
  apply Subtype.ext
  funext i
  cases Subsingleton.elim (emptyState c) i
  exact by simp [unitCycle,NormalizedCube.basis]

/-- Actual no-hole no-link evaluation in the supplied labels is the prescribed unit. -/
theorem evaluates_empty (F : DiagramChoice) {d : NullaryDrawing empty}
    (h : ballSurface d = ∅) :
    (labelSystem (complexPresentations F)).nullaryValue d = unitLabel F := by
  erw [EmptyBoundary.label_eq_smul emptyLink_hasEmptySupport F
      (EmptyBoundary.hasValue_empty emptyLink_hasEmptySupport h), unitLabel_eq,
      one_smul ℂ (unitLabel F)]

lemma support_emptyDrawing : ballSurface BallOperations.emptyDiagram = ∅ := by
  unfold ballSurface
  rw[PuncturedSurface.exteriorSurface, show BallOperations.emptyDiagram.surface.support =
      (∅:Set AmbientSpace) from rfl,
    Set.empty_inter, Set.empty_inter]

lemma unitLabel_spans (F : DiagramChoice) (x : (gradedSpaces F).Total empty) :
    ∃ c : ℂ, x = c • unitLabel F := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0,(zero_smul ℂ (unitLabel F)).symm⟩
  | add _ _ h i =>
    obtain ⟨a, h⟩ := h
    obtain ⟨b, i⟩ := i
    exact ⟨a+b, by erw[add_smul a b (unitLabel F), h, i]⟩
  | of j x =>
    change ∃c : ℂ, (gradedSpaces F).includeComponent empty _ x = c • _
    by_cases h : j = 0
    · subst j
      obtain ⟨c, g⟩ := EmptyLink.span _ x
      exact ⟨c, (congrArg _ g).trans (map_smul ((gradedSpaces F).includeComponent empty 0) ..)⟩
    have : Subsingleton ((gradedSpaces F).Component empty j) := homology_subsingleton _ _ h
    exact ⟨0, by rw [Subsingleton.elim x 0, map_zero];exact (zero_smul ℂ (unitLabel F)).symm⟩

lemma vacuumSpans {V : GradedSpaces} (v : LabelSystem V) :
    Locality.VacuumSpans (ballData v) := by
  intro x
  let s := LinkPresentation.standard empty
  obtain ⟨c, k⟩ := unitLabel_spans Diagram.chooseDiagram
    ((standardLabels.presentationEquiv s).symm (v.presentationEquiv s x))
  refine ⟨c, (v.presentationEquiv s).injective ?_⟩
  have a := (standardLabels.presentationEquiv s).apply_symm_apply (v.presentationEquiv s x)
  have b :
      unitLabel Diagram.chooseDiagram = standardLabels.nullaryValue BallOperations.emptyDiagram :=
    (evaluates_empty Diagram.chooseDiagram support_emptyDrawing).symm
  rw [k, b, map_smul, standardLabels.nullaryValue_in_presentation (s.represents_nullaryMap _)] at a
  erw [map_smul]
  refine a.symm.trans ?_
  rw [←v.nullaryValue_in_presentation (s.represents_nullaryMap _)]
  exact congrArg (fun y => c • v.presentationEquiv s y) ((lowArityEvaluation v).nullaryValue_eq _)

end

end OAI.Geometry.Skein.TangleMovie.NormalizedEvaluation

namespace OAI.Geometry.Skein.TangleMovie

noncomputable section
open Skein DiskReading
open BallOperations BallOperations.Axioms
open SignedMovie
open _root_.OAI.Geometry.Skein.ArityExtension (negativeLink EvaluationChange)
open _root_.OAI.Geometry.Skein.EulerShift (ballShift)

namespace NormalizedEvaluation
variable {V : GradedSpaces} (v : LabelSystem V)

def splitOperations : SplitProduct V where
  product := Locality.cutProduct (evaluationLaws v)
  graded p n := Locality.homogeneous_cutProduct (evaluationLaws v) (eulerShift v) p n
  graded_swap p n := Locality.cutProduct_swap (evaluationLaws v) p n
  interchange p t := Locality.cut_interchange (evaluationLaws v) (vacuumSpans v) p t
  spans y := SplitLink.mem_span_cut v y
  ne_zero p := SplitLink.cut_ne_zero v p

/-- The signed movies, right on `LabelSystem`. -/
def ballOperations : LowArityOperations V where
  toRimMaps := v.boundaryAction
  toSplitProduct := splitOperations v
  unaryMap := v.unaryMap
  nullaryValue := v.nullaryValue
  unary_graded := v.homogeneous_unaryMap
  nullary_graded := v.homogeneous_nullaryValue
  unary_natural := v.unary_naturality
  nullary_natural := v.nullary_naturality
  unary_comp := v.unaryMap_comp
  unary_nullary_comp := v.nullaryValue_plug
  unit d t _ := v.unaryMap_cylinder d t
  split_unary q := Locality.unary_cut (lowArityEvaluation v) (evaluationLaws v) q
  split_left q := Locality.unary_split_left (lowArityEvaluation v) (evaluationLaws v) q
  split_right q := Locality.unary_split_right (lowArityEvaluation v) (evaluationLaws v) q
  split_nullary q := Locality.nullary_split (lowArityEvaluation v) (evaluationLaws v) q

def enclosure : ArityExtension.EvaluationChange (ballOperations v).unaryData := ⟨(ballData v).enclose⟩

lemma agrees_at_arity_one : (enclosure v).AgreesUpTo 1 := by
  rintro (_|_|n) l K d j h
  · cases Subsingleton.elim Diagram.vacuumLinks l
    cases Subsingleton.elim (Fin.elim0 : Fin 0 → Bidegree) j
    refine MultilinearMap.ext fun x => V.include_injective K _ ?_
    rw [(ballOperations v).nullary_apply d]
    rw [show x = (LowArityDrawing.labeledNullary d (ballData v)).labels from funext
        fun i => i.elim0]
    exact (Filling.evaluation_list (LowArityDrawing.labeledNullary d (ballData v))).symm.trans
      ((lowArityEvaluation v).nullaryValue_eq d).symm
  · have : Subsingleton (Fin (0+1)) := inferInstanceAs (Subsingleton (Fin 1))
    obtain ⟨L, rfl⟩ : ∃ L, l = fun _ => L := ⟨_, LowArityOperations.fin_one_const l⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = fun _ => i :=
      ⟨_, funext fun k => congrArg j (Subsingleton.elim (k : Fin 1) (0 : Fin 1))⟩
    refine MultilinearMap.ext fun x => V.include_injective K _ ?_
    rw [(ballOperations v).unary_apply (L := L) d]
    suffices ∀ y, x = (fun _ => y) → _ from this (x 0) (funext fun k => congrArg x
          (Subsingleton.elim (k : Fin 1) _))
    rintro y rfl
    exact (Filling.evaluation_list (LowArityDrawing.labeledUnary d (ballData v) i y)).symm.trans
      ((lowArityEvaluation v).unaryMap_incl d i y).symm
  omega

theorem agreesOnGenerators : (ballOperations v).AgreesOnGenerators (enclosure v) where
  retains_unary := agrees_at_arity_one v
  split := by
    intro q K d a b s u i
    have h : Locality.CanonicalSplit q K := {
      normal_ne_zero := by
        have t := i.left _ (s.port.center_body _)
        intro e; rw[e] at t
        exact lt_irrefl _ t
      separated := fun x w => i.avoidsPlane _ (Metric.sphere_subset_closedBall x.prop)
        (FramedSubmanifold.frame_ne _|>.mp (by
          rw[(d.valid.outerCollar _ (not_lt.mpr (le_of_eq x.prop.symm))).self_of_nhds]
          exact K.cone.frame_ne.mpr (by simpa using (K.cone_radial 0 x).mpr w)))
      left := rfl
      right := rfl }
    let j : SplitsAs q d a b :=
      ⟨by rw [i.inputs,i.left_input,i.right_input];rfl,
        fun _ w => (List.mem_singleton.mp (i.left_input ▸ w)) ▸ i.left,
        fun _ w => (List.mem_singleton.mp (i.right_input ▸ w)) ▸ i.right,
        i.avoidsPlane, i.left_frame, i.right_frame⟩
    exact (Locality.evaluate_division (evaluationLaws v) h j).trans
      (congrArg (fun z => z a.evaluation b.evaluation) (Locality.cutProduct_eq_splitProduct (evaluationLaws v) h).symm)

theorem validExtension : (ballOperations v).ValidExtension (enclosure v) where
  toAgreesOnGenerators := agreesOnGenerators v
  evaluationLaws := evaluationLaws v
  spansBySplits :=
    (BallContraction.Splitting.splitting_iff_splitPairsSpan (H := (enclosure v).ballOperations)
      (evaluationLaws v) (eulerShift v) v.boundaryAction.gradedReparam_id).mpr (agreesOnGenerators v).splitPairsSpan

/-- `r` on the labels, exactly the ordinary-ball movie computations. -/
theorem computes_iff_enclose_eq {K : FramedLink}
    {n : ℕ} {l : Fin n → FramedLink} {d : BallDiagram l K} {i x y} :
    Computes (ballOperations v) Generators.all d i x y ↔ (ballData v).enclose d i x = y :=
  (generates_all _).computes_iff (validExtension v)

end NormalizedEvaluation

end

end OAI.Geometry.Skein.TangleMovie

/-! ## One ball -/

namespace OAI.Geometry.Skein.TangleMovie

noncomputable section
open Skein Khovanov
open BallOperations BallOperations.Axioms
open SignedMovie
open _root_.OAI.Geometry.Skein.ArityExtension (negativeLink EvaluationChange AvoidsEquator)
open _root_.OAI.Geometry.Skein.EulerShift (ballShift)

abbrev grading := gradedSpaces Diagram.chooseDiagram

open NormalizedEvaluation

def ballInputs : DiagramOperations.MovieData := ballOperations standardLabels

abbrev ballData := DiagramOperations.ballOperations ballInputs

theorem enclose_eq {n} {l : Fin n → FramedLink} {K}
    (d : BallDiagram l K) i x :
    TangleMovie.ballData.enclose d i x = (NormalizedEvaluation.ballData standardLabels).enclose d i
      x :=
  (computes_iff_enclose_eq standardLabels).mp
    ((DiagramOperations.computes_iff_eval_eq ballInputs ..).mpr rfl) |>.symm

open _root_.OAI.Geometry.Skein.DiskReading (IndexedFilling Filling Slot)

open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles Projection Projection.BallEvaluation

variable {n : ℕ} {l : Fin n → FramedLink} {K : FramedLink}

abbrev scriptWithLabels (d : BallDiagram l K)
    (j) (y : TangleMovie.ballData.Labels l j) : IndexedFilling
      (NormalizedEvaluation.ballData standardLabels) K :=
  ⟨_, _, j, d, y⟩

theorem enclose_eq_evaluation {d : BallDiagram l K}
    {j} {y : TangleMovie.ballData.Labels l j}
    {r X} {b : ClosedTangles.RealizedComplex X} {x} {z : LinkPresentation K} {a}
    (h : InputTensor standardLabels (scriptWithLabels d j y).list.holes r b x)
    (p : NormalizedEvaluation.RepresentsMap b r z d.surface a) :
    standardLabels.presentationEquiv z (grading.includeComponent _ _
        (TangleMovie.ballData.enclose d j y)) = a.homologyMap x := by
  rw [enclose_eq]
  exact (congrArg _ (Filling.evaluation_list (scriptWithLabels d j y)).symm).trans
    (h.evaluation_eq (z := z) p)

end

end OAI.Geometry.Skein.TangleMovie

/-! ## Use actual signed computations on closed labels -/

namespace OAI.Geometry.Skein.TangleMovie.ClosedWord

noncomputable section

open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles
open Lee.BasedTangle Lee.Diagram
open SignedMovie
open scoped Matrix
open Classical
attribute [-simp] sign_of_ne

open Equivariant
open Lee.Khovanov.ClosedTangles (RealizedComplex)
variable {X Y Z : FilteredComplex} {x y z : ClosedTangles.ClosedWord}

def transport {x y : ClosedTangles.ClosedWord} (h : x = y) : Kh x ≃ₗ[ℂ] Kh y :=
  h ▸ LinearEquiv.refl ..

def movieMap {x y : ClosedTangles.ClosedWord} (f : ClosedMap) (h : x = f.source)
    (i : f.target = y) :
    Kh x→ₗ[ℂ] Kh y :=
  (transport i).toLinearMap.comp <| (inducedMap f.isCycle).comp (transport h).toLinearMap

lemma movieMap_in_realization {f : ClosedMap} {s : RealizedComplex X} {t : RealizedComplex Y}
    {a : FilteredMap X Y}
    (h : s.word = f.source) (i : f.target = t.word)
    (e : SignedMovie.Realizes s t f.ordinary a) (w : s.realization.shift = t.realization.shift)
      (u) :
      homologyEquiv t (movieMap f h i u) = a.homologyMap (homologyEquiv s u) := by
    cases f
    cases h
    cases i
    rw [e.unique (realizes_toFilteredMap _ _ w)]
    exact homologyEquiv_inducedMap ..

end

end OAI.Geometry.Skein.TangleMovie.ClosedWord

/-! ## Signed gl₂ actions on collars -/

namespace OAI.Geometry.Skein.TangleMovie.ClosedWord

noncomputable section

open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles
open Lee.BasedTangle Lee.Diagram
open SignedMovie
open scoped Matrix
open Classical
attribute [-simp] sign_of_ne

open Equivariant
open Projection

variable {N D : ConeChart} {W Z : FramedSurface} {l r : List ConeChart}
  {f g : Equivariant.ClosedMap} {b : Projection.ClosedMap}

def EvaluatesSheet (l : List ConeChart) (N : ConeChart) (W : FramedSurface)
    (f : Equivariant.ClosedMap) :=
  ∃ s : List LocatedLink, ∃ Z : FramedSurface, ∃ p : AmbientHomeomorph,
  PositiveOrderedCones s N.link Z ∧ ConeEquivalence p l (s.map LocatedLink.translatedChart) N
    (standardChart N.link) W Z ∧
     ∃ a d, GenericEnds Z a d ∧ EvaluatesClosed Z a d f

namespace EvaluatesSheet

theorem ordinary (h : EvaluatesSheet l N W f) : SurfaceMap l N W f.ordinary := by
  obtain ⟨s, Z, p, j, c, a, d, e, u⟩ := h
  obtain ⟨_, _, _, _, w⟩ := j.exists_orderedFamily
  exact ⟨s, Z, p, j, c, u.ordinary.limitingMovieMap e w.toConicalMovie.upperCompactAt
      w.zeroOffSupport⟩

end EvaluatesSheet

open Projection.BallEvaluation
open Skein DiskReading

def EvaluatesDrawing (d : ConePresentation) (l : List BallEvaluation.InputBall)
    (S : FramedSheet) (f : Equivariant.ClosedMap) :=
   ∃k, BallEvaluation.BallRepresentatives l k ∧ EvaluatesSheet (k.map EmbeddedBall.coneChart)
     d.toConeChart (BallEvaluation.coordinateSurface S) f

namespace EvaluatesDrawing
open Projection.BallEvaluation
variable {d : ConePresentation} {r : List InputBall} {S : FramedSheet}

lemma ordinary (h : EvaluatesDrawing d r S f) : RepresentsMap d r S f.ordinary :=
   let ⟨_, k, j⟩ := h; ⟨_, k, j.ordinary⟩

end EvaluatesDrawing

end

end OAI.Geometry.Skein.TangleMovie.ClosedWord

namespace OAI.Geometry.Skein.TangleMovie.ClosedWord

noncomputable section

open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles
open Lee.BasedTangle Lee.Diagram
open SignedMovie
open scoped Matrix
open Classical
attribute [-simp] sign_of_ne

open Equivariant

structure AlignedMap (f : ClosedMap) {X Y : FilteredComplex} (s : RealizedComplex X)
    (t : RealizedComplex Y) :
    Prop where
  source_eq : s.word = f.source
  target_eq : f.target = t.word
  equal_shifts : s.realization.shift = t.realization.shift

namespace AlignedMap
variable {f : ClosedMap} {X Y : FilteredComplex} {s : RealizedComplex X} {t : RealizedComplex Y}
     (u : AlignedMap f s t)

include u
def matrix : WordMaps s.word t.word :=
   u.source_eq.symm ▸ u.target_eq ▸ f.matrix

omit u in
private lemma transport_cycle {x y z w : ClosedTangles.ClosedWord} {e : x = z} {g : w = y} {q : ℤ}
    {a : WordMaps z w}
    (b : Cycle 0 q a) : Cycle (x := x) (y := y) 0 q (e.symm ▸ g ▸ a) := by
  cases e;cases g;exact b

lemma is_cycle : Cycle 0 f.quantumDegree u.matrix := transport_cycle (e := u.source_eq) f.isCycle

def filteredMap : FilteredMap X Y :=
   toFilteredMap s t _ u.matrix u.is_cycle

lemma reconstruct : Equivariant.MovieMap.mk s.word t.word f.quantumDegree u.matrix u.is_cycle = f := by
  exact reconstruct.transport s.word t.word f u.source_eq u.target_eq _
 where
  transport (x y : ClosedTangles.ClosedWord) (f : ClosedMap) (e : x = f.source) (h : f.target = y) (w) :
        Equivariant.MovieMap.mk x y f.quantumDegree (e.symm ▸ h ▸ f.matrix) w = f := by
    cases f; cases e;cases h;rfl

theorem realizes : SignedMovie.Realizes s t f.ordinary u.filteredMap := by
  have h :=
     show SignedMovie.Realizes s t (MovieMap.mk s.word t.word f.quantumDegree u.matrix
         u.is_cycle).ordinary u.filteredMap
        from realizes_toFilteredMap s t u.equal_shifts
  rwa [u.reconstruct] at h

variable (x : Kh s.word)

theorem homologyEquiv_movieMap :
    homologyEquiv t (movieMap f u.source_eq u.target_eq x) = u.filteredMap.homologyMap
      (homologyEquiv s x) :=
   movieMap_in_realization _ _ u.realizes u.equal_shifts _

end AlignedMap

end

end OAI.Geometry.Skein.TangleMovie.ClosedWord

namespace OAI.Geometry.Skein.TangleMovie.ClosedWord

noncomputable section

open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles
open Lee.BasedTangle Lee.Diagram
open SignedMovie
open scoped Matrix
open Classical
attribute [-simp] sign_of_ne

open Equivariant
open Projection Projection.BallEvaluation Skein BallOperations
open _root_.OAI.Geometry.Skein.EulerShift (ballShift)

variable {V : GradedSpaces} (v : LabelSystem V) {L R : FramedLink}
    {s : LinkPresentation L} {t : LinkPresentation R} {f : Equivariant.ClosedMap}

def labelEquiv (t : LinkPresentation R) : Kh t.realization.word ≃ₗ[ℂ] V.Total R :=
    (homologyEquiv t.realization).trans (v.presentationEquiv t).symm

lemma presentationEquiv_labelEquiv (y) :
    v.presentationEquiv t (labelEquiv v t y) = homologyEquiv t.realization y :=
    LinearEquiv.apply_symm_apply ..

lemma homogeneous_labelEquiv_iff {j y} :
   V.HasDegree j (labelEquiv v t y) ↔ HasFramedDegree _ t.linkCone.link.curve.framingNumber j
     y := by
  rw [v.homogeneous_presentationEquiv_iff, presentationEquiv_labelEquiv, ←hasFramedDegree_iff,
      t.shift_eq_framing]

lemma framing_eq_sum {d l S}
   (w : EvaluatesDrawing d l S f) :
    totalFraming (l.map InputBall.genericLink) = d.link.curve.framingNumber  :=
  let ⟨_, y, z⟩ := w
  (congrArg totalFraming y.keys.symm).trans z.ordinary.framing_sum

end

end OAI.Geometry.Skein.TangleMovie.ClosedWord

/-! ## Signed labels and ordered fillings -/

namespace OAI.Geometry.Skein.TangleMovie.ClosedWord

noncomputable section

open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles
open Lee.BasedTangle Lee.Diagram
open SignedMovie
open scoped Matrix
open Classical
attribute [-simp] sign_of_ne

open Equivariant NormalizedEvaluation
open Projection Projection.BallEvaluation Skein BallOperations
open _root_.OAI.Geometry.Skein.DiskReading (Slot Filling IndexedFilling)

variable {V : GradedSpaces} (v : LabelSystem V) {K L R : FramedLink}

/-- Build an ordered bundle, with *actual* labels at each `Slot`, and the signed kh class for
the canonical tensor recording. -/
inductive InputClasses :
      List (Slot (NormalizedEvaluation.ballData v)) → List InputBall →
      {X : FilteredComplex} → (p : RealizedComplex X) → Kh p.word → Prop where
  | nil : InputClasses [] [] .vacuum ClosedWord.unit
  | cons (t:Slot (NormalizedEvaluation.ballData v)) (s:LinkPresentation t.link) (b:Kh s.realization.word)
      {l r X} {p : ClosedTangles.RealizedComplex X} {x}
      (z : V.includeComponent _ _ t.label = labelEquiv v s b)
      (xs : InputClasses l r p x) :
     InputClasses (t::l) (s.inputBall t.port :: r)
       (s.realization.pair p) (ClosedWord.pair _ _ b x)

namespace InputClasses
variable {v} {l : List (Slot (NormalizedEvaluation.ballData v))} {r : List InputBall}
    {X : FilteredComplex} {p : ClosedTangles.RealizedComplex X} {x : Kh p.word}

lemma toInputTensor (h : InputClasses v l r p x) : InputTensor v l r p (homologyEquiv p x) := by
  induction h with
  | nil => rw [homologyEquiv_unit]; exact .nil
  | cons t s b e _ ih =>
    rw [homologyEquiv_pair, ←presentationEquiv_labelEquiv v, ←e]
    exact .cons t s ih

lemma shift_eq_sum (h : InputClasses v l r p x) :
    p.realization.shift = totalFraming (r.map InputBall.genericLink) := by
   induction h with
   | nil => rfl
   | cons t s b _ _ ih =>
     change s.realization.realization.shift + _ = _
     rw[s.shift_eq_framing, ih]
     rfl

variable {z : LinkPresentation L} {S : FramedSheet} {f : Equivariant.ClosedMap}

lemma alignedMap (h : InputClasses v l r p x) (w : EvaluatesDrawing z.cone r S f) :
      AlignedMap f p z.realization :=
   ⟨h.toInputTensor.word_eq.trans w.ordinary.ends.1.symm,
     w.ordinary.ends.2.trans z.word_eq.symm,
     h.shift_eq_sum.trans ((framing_eq_sum w).trans z.shift_eq_framing.symm)⟩

lemma represents (h : InputClasses v l r p x)
    (w : EvaluatesDrawing z.cone r S f) :
    NormalizedEvaluation.RepresentsMap p r z S (h.alignedMap w).filteredMap :=
      ⟨f.ordinary, w.ordinary, (h.alignedMap w).realizes⟩

end InputClasses

end

end OAI.Geometry.Skein.TangleMovie.ClosedWord

/-! ## m and its reconstructed all-arity, in actual signed readings -/

namespace OAI.Geometry.Skein.TangleMovie.ClosedWord

noncomputable section

open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles
open Lee.BasedTangle Lee.Diagram
open SignedMovie
open scoped Matrix
open Classical
attribute [-simp] sign_of_ne

open Equivariant
open Projection Projection.BallEvaluation Skein BallOperations
open _root_.OAI.Geometry.Skein.EulerShift (ballShift)
open _root_.OAI.Geometry.Skein.ArityExtension (AvoidsEquator negativeLink)

abbrev standardLabelEquiv {K : FramedLink} (s : LinkPresentation K) := labelEquiv standardLabels s

variable {K L : FramedLink} {s : LinkPresentation K} {t : LinkPresentation L}
  {f : Equivariant.ClosedMap}

variable {n : ℕ} {l : Fin n→FramedLink}

theorem enclosure_eq {d : BallDiagram l L}
    {j}{y : ballData.Labels l j}
    {r X}{p : ClosedTangles.RealizedComplex X}{x}
    (h : InputClasses standardLabels (scriptWithLabels d j y).list.holes r p x)
    (w : EvaluatesDrawing t.cone r d.surface f) :
    grading.includeComponent _ _ (ballData.enclose d j y) =
      standardLabelEquiv t (movieMap f (h.alignedMap w).source_eq (h.alignedMap w).target_eq
          x) := by
    apply (standardLabels.presentationEquiv t).injective
    rw[presentationEquiv_labelEquiv, (h.alignedMap w).homologyEquiv_movieMap]
    exact enclose_eq_evaluation h.toInputTensor (h.represents w)

end

end OAI.Geometry.Skein.TangleMovie.ClosedWord
