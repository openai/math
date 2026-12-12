import OAI.Geometry.Skein.DiskEnhancement.Juxtaposition
import OAI.Geometry.Skein.DiskEnhancement.VerticalLifts

/-!
The comparison on generating operations gives a coherent model for the enhanced disk action.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.FramedFamily
  OAI.Geometry.Skein.PhasedTangle OAI.Geometry.Skein.Cylinder OAI.Geometry.Skein.CylinderReparam
  OAI.Geometry.Skein.CylinderMovie
open OAI.Geometry.Skein.CouponArray OAI.Geometry.Skein.SpatialAlgebra

variable [IntervalOperations]
variable {C : CylinderAlgebra .bare} {o : PrismExtension C}
  {X : Geometry.Skein.DiskEnhancement.VerticalEvaluation o}
variable {A : (Geometry.Skein.DiskEnhancement.point C).Lift}
  {E : Geometry.Skein.DiskEnhancement.FamilyEnhancement o A}
variable {v : ArrayAction}
variable {P Q : Topology.Prism} {m n k : ℕ}

variable {S : Geometry.Skein.DiskEnhancement.HorizontalSystem v} {D : MarkedDG.MapClass} {I : Type}
open OAI.CategoryTheory.DG.MarkedDG

section
omit [IntervalOperations]
variable {R : SubsetDiagram I MarkedDG}
variable {Y : MarkedDG}

lemma Geometry.Skein.DiskEnhancement.paste_unaryArrow (u : Fin 1 → MarkedDG) (f : u 0 ⟶ Y)
    (q : ∀ i, SupportedMap R (u i)) (d : SupportedMap.DisjointSupports q) :
    (IndexedTensor.choose u).substitute q d (Geometry.Skein.DiskEnhancement.unaryArrow u f) =
      (q 0).post f := by
  apply SupportedMap.ext_eval
  intros; simp [Geometry.Skein.DiskEnhancement.unaryArrow]

lemma Geometry.Skein.DiskEnhancement.paste_binaryArrow (u : Fin 2 → MarkedDG) (f : u 0 ⊗ u 1 ⟶ Y)
    (q : ∀ i, SupportedMap R (u i)) (d : SupportedMap.DisjointSupports q) :
    (IndexedTensor.choose u).substitute q d (Geometry.Skein.DiskEnhancement.binaryArrow u f) =
      ((q 0).pair (q 1) (d (by decide))).post f := by
  apply SupportedMap.ext_eval
  intros; simp [Geometry.Skein.DiskEnhancement.binaryArrow]

lemma Geometry.Skein.DiskEnhancement.paste_null (u : Fin 0 → MarkedDG) (y : Y.Obj)
    (q : ∀ i, SupportedMap R (u i)) (d : SupportedMap.DisjointSupports q) :
    (IndexedTensor.choose u).substitute q d (SupportedMap.constObj _ y) =
      (SupportedMap.unit R).post (state y) := by
  apply SupportedMap.ext_eval
  intros; simp [SupportedMap.constObj, state]

lemma CategoryTheory.DG.MarkedDG.MapClass.inputTuple {J : Type} [Finite J] {U : J → MarkedDG}
    (D : MapClass) (r : R.Strong) (B : IndexedTensor U)
    {p : ∀ i, SupportedMap R (U i)} (d : SupportedMap.DisjointSupports p)
    (a : ∀ i, D.Special (p i).map) (s : Set J) :
    D.Special (B.pack p d s).map := by
  suffices ∀ {t} {w : t ⊆ Set.univ} {q},
      B.PackedOn (fun i _ => p i) t w q → D.Special q.map from this (B.packedOn ..)
  intro t w q h
  induction h with
  | empty =>
    have v := D.pre (dk_of_iso R.unit.hom) D.unit
    rw [comp_id] at v
    exact D.post v (dk_of_iso B.diagram.unit.inv)
  | single i => exact D.post (a i) (dk_of_iso (B.singletonIso i).inv)
  | pair _ b _ _ dis u v =>
    have dk {s t : Set I} (e : Disjoint s t) :
        DKEquivalence (R.decompose ⟨e, rfl⟩) := by
      let := r (show DisjointUnion (s ∪ t) s t from ⟨e, rfl⟩)
      exact dk_of_iso _
    exact D.post (D.pre (dk dis) (D.tensor u v)) (dk_of_iso (B.assemble b).hom)

end

variable {R : SubsetDiagram I MarkedDG}

namespace Geometry.Skein.DiskEnhancement.VerticalIdentification
variable (b : VerticalIdentification E X)
variable (g : (pointComposition A).AdmissibilitySystem D)

def AdmissibleAt (t : P) {x y : VertexLabel P} (p : Feasible x y)
    (q : SupportedMap R (X.cat (familyColor p))) :=
  (g.atCell (x.conf t) (y.conf t)).Admissible (q.map ≫ b.evaluateOperand p t)

lemma admissibleAt_dk (t : P) {x y : VertexLabel P} (p : Feasible x y)
    (q : SupportedMap R (X.cat (familyColor p))) (h : DKEquivalence q.map) :
    b.AdmissibleAt g t p q :=
  (g.atCell ..).dk (h.comp (b.dk p t))

namespace AdmissibleAt
variable {b g}

lemma special {t : P} {x y : VertexLabel P} {p : Feasible x y}
    {q : SupportedMap R (X.cat (familyColor p))} (h : b.AdmissibleAt g t p q) :
    D.Special q.map :=
  D.reflect ((g.atCell ..).special h) (b.dk p t).qff

lemma post_unaryMap {t : P} {x y : VertexLabel P} {p : Feasible x y}
    {q : SupportedMap R (X.cat (familyColor p))} (h : b.AdmissibleAt g t p q)
    (w : CouponArray.Height P) : b.AdmissibleAt g t p (q.post (b.unaryMap p w)) := by
  change (g.atCell (x.conf t) (y.conf t)).Admissible
    ((q.map ≫ b.unaryMap p w) ≫ b.evaluateOperand p t)
  rw [assoc, b.unaryMap_t, ← assoc]
  refine (g.atCell _ _).equivalentArrows ?_ h
  have a :=
    EquivalentArrows.pre ⟨_, (pointReparam A (x.conf t) (y.conf t) (w.get t)).via⟩
      (q.map ≫ b.evaluateOperand p t)
  rwa [comp_id] at a

lemma post_binaryMap {t : P} {x y z : VertexLabel P} {p : Feasible x y} {r : Feasible y z}
    (s : R.Strong) {u : SupportedMap R (X.cat (familyColor p))} {v : SupportedMap R
        (X.cat (familyColor r))}
    (h : b.AdmissibleAt g t p u) (k : b.AdmissibleAt g t r v) (d : Disjoint u.support v.support)
    (w : SplitHeights P) :
    b.AdmissibleAt g t (feasible_comp p r) ((u.pair v d).post (b.binaryMap p r w)) := by
  let e : DisjointUnion _ u.support v.support := ⟨d, rfl⟩
  let := s e
  change (g.atCell (x.conf t) (z.conf t)).Admissible
    (((R.decompose e ≫ (u.map ⊗ₘ v.map)) ≫ b.binaryMap p r w) ≫ b.evaluateOperand (feasible_comp p r) t)
  erw [assoc, b.binaryMap_t, assoc, ← assoc (u.map ⊗ₘ v.map), tensorHom_comp_tensorHom]
  refine (g.atCell _ _).pre (dk_of_iso _) ((g.atCell _ _).equivalentArrows ?_
    (g.mul (x.conf t) (y.conf t) (z.conf t) h k))
  exact EquivalentArrows.pre ⟨_, (pointStack A (x.conf t) (y.conf t) (z.conf t) (w.get t)).via⟩ _

end AdmissibleAt

def AdmissibleTerm (t : P) (s : VerticalColumn P m) (u : VerticalMap P m n) (j : Fin n)
    (q : VerticalArrow X s u j) : Prop :=
  ∀ ⦃I : Type⦄ ⦃R : SubsetDiagram I MarkedDG⦄ (_ : R.Strong)
    (w : ∀ i, SupportedMap R (X.cat (s.face i))) (d : SupportedMap.DisjointSupports w),
    (∀ i, b.AdmissibleAt g t (s.feasible i) (w i)) →
      b.AdmissibleAt g t ((s.cut u).feasible j) ((X.tensorFamily s.face).substitute w d q)

lemma AdmissibleTerm.seq {b : VerticalIdentification E X}
    {g : (pointComposition A).AdmissibilitySystem D}
    {t : P} {s : VerticalColumn P m} {u : VerticalMap P m n} {w : VerticalMap P n k} {i : Fin k}
    {f : ∀ j, VerticalArrow X s u j} {q}
    (e : b.AdmissibleTerm g t (s.cut u) w i q)
    (h : ∀ j, b.AdmissibleTerm g t s u j (f j)) (a : SupportedMap.DisjointSupports f) :
    b.AdmissibleTerm g t s (u.seq w) i ((X.tensorFamily (s.cut u).face).substitute f a q) := by
  intro I R sR r d hr
  rw [IndexedTensor.substitute_substitute]
  exact e sR _ _ (fun j => h j sR r d hr)

variable (t : P) (bs : VerticalGeneratorLaws S)

lemma admissibleTerm_nullary (bs : VerticalGeneratorLaws S) (s : VerticalColumn P 0)
    (z : HeightTuple P 0) :
    b.AdmissibleTerm g t s z.verticalBar 0 (nullaryArrow X (S.verticalTerm s z.verticalBar 0)) := by
  intro I R sR r d hr
  let p := (s.cut z.verticalBar).feasible 0
  let y := emptyLabel (S.verticalTerm s z.verticalBar 0)
  erw [nullaryArrow, paste_null]
  change (g.atCell _ _).Admissible ((R.unit.hom ≫ state (X := X.cat (familyColor p)) y) ≫
      b.evaluateOperand p t)
  erw [assoc, state_map, b.evaluateOperand_obj, bs.pureGenerators]
  exact (g.atCell _ _).pre (dk_of_iso _) (g.point _)

include bs

lemma admissibleTerm (st : GeneratedByBinary) (s : VerticalColumn P m) (u : VerticalMap P m n)
    (j : Fin n) :
    b.AdmissibleTerm g t s u j ((b.verticalOps bs st P).col s u j) := by
  let V := b.verticalOps bs st P
  refine st P (fun m n u => ∀ s j, b.AdmissibleTerm g t s u j (V.col s u j))
    ?_ ?_ ?_ ?_ m n u s j
  · rintro m n _ ⟨d, rfl⟩ s j
    erw [(b.verticalOps_supportedLift bs st s _ j).unique (b.chosenLift_slice S s d j)]
    intro I R sR r d' hr
    erw [IndexedTensor.substitute_var]
    exact hr (d.index j)
  · intro m z le s i
    obtain rfl : i = 0 := Subsingleton.elim ..
    interval_cases m
    · erw [(b.verticalOps_supportedLift bs st s _ 0).unique (b.chosenLift_zero bs s z)]
      exact b.admissibleTerm_nullary g t bs s z
    · erw [(b.verticalOps_supportedLift bs st s _ 0).unique (b.chosenLift_one bs s z)]
      intro I R sR r d hr
      erw [unaryTerm, paste_unaryArrow]
      exact (hr 0).post_unaryMap _
    · erw [(b.verticalOps_supportedLift bs st s _ 0).unique (b.chosenLift_two bs s z)]
      intro I R sR r d hr
      erw [binaryTerm, paste_binaryArrow]
      exact AdmissibleAt.post_binaryMap sR (hr 0) (hr 1) _ _
  · intro m n k u w hu hw s i
    rw [V.seq s u w i (V.disjointInputs s u)]
    exact (hw (s.cut u) i).seq (hu s) (eapart (V.disjointInputs s u))
  · intro m n u hu s j
    rw [(b.verticalOps_supportedLift bs st s u j).unique
      (b.verticalOps_supportedLift bs st s (u.seq (.one _ j)) 0).post]
    exact hu j s 0

end Geometry.Skein.DiskEnhancement.VerticalIdentification

section
omit [IntervalOperations]
variable {Z : MarkedDG} {J : Type} [Finite J] {U : J → MarkedDG}

lemma CategoryTheory.DG.MarkedDG.MapClass.coherentEnd_sub (D : MapClass) (r : R.Strong)
    (L : IndexedTensor U) (q : SupportedMap L.diagram Z) (h : QuasiFullyFaithful q.map)
    (w : ∀ i, SupportedMap R (U i)) (d : SupportedMap.DisjointSupports w)
    (e : ∀ i, D.Special (w i).map) :
    CoherentEnd (L.substitute w d q).map :=
  h.coherentEnd_post.mpr (D.coherentScalar (D.inputTuple r L d e q.support)).coherentEnd

lemma Geometry.Skein.DiskEnhancement.ff_sub (r : R.Strong) (L : IndexedTensor U)
    (q : SupportedMap L.diagram Z) (h : QuasiFullyFaithful q.map)
    (w : ∀ i, SupportedMap R (U i)) (d : SupportedMap.DisjointSupports w)
    (e : ∀ i, QuasiFullyFaithful (w i).map) :
    QuasiFullyFaithful (L.substitute w d q).map :=
  (qff_tensorStable.pack r L d e q.support).comp h

end

variable {a z : ArrayIdx}

abbrev Geometry.Skein.DiskEnhancement.columnMap (B : Geometry.Skein.DiskEnhancement.VerticalAction S
      X)
    (x : Layout P a) (u : Geometry.Skein.DiskEnhancement.VerticalMap P a.2 n) (j : Fin n)
      (i : Fin a.1) :
    X.supportedMap x.edgeColor ((Geometry.Skein.DiskEnhancement.trim x u).edgeColor (i, j)) :=
  Geometry.Skein.DiskEnhancement.InterchangeAt.entries (B.ops P) x u j i

namespace Geometry.Skein.DiskEnhancement.VerticalIdentification
variable (b : VerticalIdentification E X) (bs : VerticalGeneratorLaws S) (st : GeneratedByBinary)

lemma rectangularComponents_special (g : (pointComposition A).AdmissibilitySystem D)
    (x : Layout P a) (u : VerticalMap P a.2 n) (j : Fin n) (i : Fin a.1) :
    D.Special (columnMap (b.verticalAction bs st) x u j i).map :=
  AdmissibleAt.special (b.admissibleTerm g P.point bs st (column x i) u j
      (X.tensorFamily x.edgeColor).strong
    (fun r => (X.tensorFamily x.edgeColor).var (i, r))
    (eapart (InterchangeAt.entries_disjointInputs (D := enhancedSyntax X P) x i))
    (fun r => b.admissibleAt_dk _ _ _ _ (dk_tensorStable.slot (X.tensorFamily x.edgeColor) (i, r))))

lemma unaryMap_dk {x y : VertexLabel P} (p : Feasible x y) (w : CouponArray.Height P) :
    DKEquivalence (b.unaryMap p w) := by
  apply (b.dk p P.point).of_comp_left
  rw [b.unaryMap_t]
  exact (b.dk p _).comp
    (EquivalentArrows.dk ⟨_, (pointReparam A _ _ _).via⟩ (dk_of_iso _))

lemma unary_ff (s : VerticalColumn P 1) (u : HeightTuple P 1) :
    QuasiFullyFaithful ((b.verticalAction bs st).verticalMap s u.verticalBar 0).map := by
  have h : (b.verticalAction bs st).verticalMap s u.verticalBar 0 = b.unaryTerm s u :=
    (b.verticalOps_supportedLift bs st s _ 0).unique (b.chosenLift_one bs s u)
  rw [h]
  exact (qff_tensorStable.slot (X.tensorFamily s.face) 0).comp (b.unaryMap_dk _ _).qff

lemma rectangularComponents_ff (x : Layout P (m, 1)) (u : HeightTuple P 1) (i : Fin m) :
    QuasiFullyFaithful (columnMap (b.verticalAction bs st) x u.verticalBar 0 i).map :=
  ff_sub (X.tensorFamily x.edgeColor).strong (X.tensorFamily (column x i).face) _
    (b.unary_ff bs st (column x i) u)
    (fun r => (X.tensorFamily x.edgeColor).var (i, r)) _ (fun r => qff_tensorStable.slot _ (i, r))

variable {b bs st} {H : HorizontalAction S X}

lemma coherentEnd_pose (g : (pointComposition A).AdmissibilitySystem D)
    (d : Interchange (b.verticalAction bs st) H) (h : LiftableAcross H)
    {f : BarFamily P a z} {x y} (e : v.Acts f x y) (j : Cell z) :
    CoherentEnd (d.rectangleAction.chart.image.barAction e j).map := by
  let p := horizontalRow (trim x f.vertical) j.2
  let sh := S.shifts (S.separate e) j.2
  exact D.coherentEnd_sub (X.tensorFamily x.edgeColor).strong
    (X.tensorFamily p.face) (H.rowOperation sh j.1) (h sh j.1)
    (columnMap (b.verticalAction bs st) x f.vertical j.2) _
    (b.rectangularComponents_special bs st g x f.vertical j.2)

lemma wide (d : Interchange (b.verticalAction bs st) H) (h : LiftableAcross H) :
    HorizontallyFullyFaithful d.rectangleAction.chart.image := by
  intro P n f u x y e
  let p := horizontalRow (trim x u.verticalBar) 0
  let sh := S.shifts (S.separate e) 0
  exact ff_sub (X.tensorFamily x.edgeColor).strong
    (X.tensorFamily p.face) (H.rowOperation sh 0) (h sh 0)
    (columnMap (b.verticalAction bs st) x u.verticalBar 0) _
    (b.rectangularComponents_ff bs st x u)

end Geometry.Skein.DiskEnhancement.VerticalIdentification

open OAI.Geometry.Skein.SignedDisk (OrderedConfig)

def Geometry.Skein.DiskEnhancement.PureOnFlatTangles
    (A : (Geometry.Skein.DiskEnhancement.point C).Lift) :
    Prop :=
  ∀ (p q : OrderedConfig) (i : Geometry.Skein.DiskEnhancement.orderedTangle p q),
    DistinctProjections i →
    CoherentScalar.PureDegreeZero ((A.cat p.config q.config).dg.homComplex i i)

namespace Geometry.Skein.DiskEnhancement.VerticalIdentification

lemma coherentEnd_point_pull (X : VerticalEvaluation o) (r : Q ⟶ P)
    (c : EdgeColor P) (n : ObjectFamily c) :
    CoherentEnd ((X.cat (c.pull r)).point (n.pull r)) ↔ CoherentEnd ((X.cat c).point n) := by
  rw [← (X.cohomologyIdentification.dk_pull c r).qff.coherentEnd_post]
  change _ ↔ CoherentEnd (state (X := X.cat c) n ≫ X.pull c r)
  rw [state_map, X.toEnhancedFamily.pull_obj]
  rfl

variable (b : VerticalIdentification E X)
include b

lemma coherentEnd_wrist (u : PureOnFlatTangles A)
    (c : EdgeColor Topology.Prism.unit) (n : ObjectFamily c) (w : SeparatedEnds c n) :
    CoherentEnd ((X.cat c).point n) := by
  induction w with
  | @ofSeparated p q c n e h =>
    have k : NonemptyFiber p.config q.config :=
      show Nonempty (DecoratedTangle (unphasedBackground diskCylinder _)) from
        e ▸ show Nonempty (DecoratedTangle (c.signature Topology.Prism.unit.point)) from ⟨n.get Topology.Prism.unit.point⟩
    obtain rfl : c = pointColor k := by
      apply LabelPair.boxColor_ext
      funext t
      obtain rfl : t = Topology.Prism.unit.point := Topology.Prism.unit_eq ..
      exact e
    change CoherentEnd (state (X := X.cat (pointColor k)) n)
    rw [← (b.dk (feasibleOf k) Topology.Prism.unit.point).qff.coherentEnd_post,
      state_map, b.evaluateOperand_obj]
    exact coherentEnd_point (u p q _ h)
  | ofFamily n l r _ ih =>
    exact (coherentEnd_point_pull X l _ n).mpr ((coherentEnd_point_pull X r _ n).mp ih)

end Geometry.Skein.DiskEnhancement.VerticalIdentification

end

end OAI

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open CouponArray SpatialAlgebra

variable [IntervalOperations] {v : ArrayAction} {S : HorizontalSystem v}

section
variable {C : CylinderAlgebra .bare} {o : PrismExtension C} {X : VerticalEvaluation o}

lemma interchange_recognizable {B : VerticalAction S X} {H : HorizontalAction S X}
    (r : InterchangeCriterion S o)
    (L : X.UniquelyDetermined) (h : LocalInterchange B H) (d : Interchange B H) :
    Recognizable stackGenerator d.rectangleAction.chart := by
  refine d.rectangleAction.recognized L ?_
  intro Y A f
  refine d.rectangleAction.preservesRectangles A f ?_
    (r.compatibleMap f d.rectangleAction.verticalAction A.verticalAction)
  have cp := h.compatibleMap f A.verticalAction A.horizontalAction (by intro P _ _ _ _ _ e; exact A.interchange P e (binaryContraction P))
  intro P k l g p q e j
  erw [(d P).row e j]
  exact cp P e j

variable {A : (point C).Lift} {E : FamilyEnhancement o A}

def VerticalIdentification.actionComparison (b : VerticalIdentification E X)
    (u : RectangleAction S X) :
    VerticalComparison S.stackLayout A u.chart.trace where
  step p := b.evaluatePoint (feasibleOf p)
  «over» p := b.evaluateOperand_mat (feasibleOf p) _
  square p q := by
    unfold StackLayout.stack
    erw [u.half]
    exact b.composeVertical_evaluateOperand (feasibleOf p) (feasibleOf q) _

/-- Horizontal generation hypothesis. -/
def HasHorizontalExtension (S : HorizontalSystem v) (o : PrismExtension C) : Prop :=
  ∀ (X : VerticalEvaluation o), X.UniquelyDetermined → BasicHorizontalLifts S X →
    ∀ B : VerticalAction S X, ∃ H, LocalInterchange B H

lemma VerticalIdentification.buildAction {D : MarkedDG.MapClass} (b : VerticalIdentification E X)
    (bs : VerticalGeneratorLaws S) (ct : RealizesStack S.stackLayout) (st : GeneratedByBinary)
    (u : PureOnFlatTangles A) (s : (pointComposition A).Strong D) (k : BasicHorizontalLifts S X)
    (r : InterchangeCriterion S o) (p : HasHorizontalExtension S o) :
    Nonempty (Model v o A separatedEnds) := by
  have l : X.UniquelyDetermined := b.locked v (E.strong s)
  obtain ⟨H, h⟩ := p X l k (b.verticalAction bs st)
  obtain ⟨g⟩ := s.admissibilitySystem
  have d : Interchange (b.verticalAction bs st) H := r.interchange _ _ h.binaryInterchange
  exact ⟨{
    stackLayout := S.stackLayout
    stackIsGeometric := ct
    chart := d.rectangleAction.chart
    recognizable := interchange_recognizable r l h d
    verticalComparison := b.actionComparison d.rectangleAction
    wide := VerticalIdentification.wide d h.liftableAcross
    strength := {
      barAction := VerticalIdentification.coherentEnd_pose g d h.liftableAcross
      point := b.coherentEnd_wrist u
    }
  }⟩

end

open SignedDisk TangleCategory Skein

variable [HasMovieOperations] {K : BallOperations} {kit : CylinderModels K}
  {films : FilmComposition K} {pl : Placements K}
variable {sect : Sector} {V : TangleAction K pl.toTangleOperations sect}
variable {cnt : BareComparison kit films pl} {M : TangleComparison films pl V}
variable {D : MarkedDG.MapClass}

lemma OrderedCriterion.model (test : OrderedCriterion cnt M D) (h : ConnectsToOrdered)
    (a : RigidEnhancement cnt M)
    (o : PrismExtension (kit.obj .bare)) (bs : VerticalGeneratorLaws S)
      (ls : HorizontalBoundaryLaws S)
    (ct : RealizesStack S.stackLayout) (st : GeneratedByBinary)
    (r : InterchangeCriterion S o) (p : HasHorizontalExtension S o) :
    Nonempty (Model v o a.lift separatedEnds) := by
  obtain ⟨E⟩ := a.familyEnhancement o
  obtain ⟨_, ⟨b⟩⟩ := verticalIdentification_exists E
  exact b.buildAction bs ct st (test.generationLaws a.orderedEnhancement).bare
    (test.strong a o h) (test.basicHorizontalLifts a h ls b) r p

end

end OAI.Geometry.Skein.DiskEnhancement
