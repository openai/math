import OAI.Geometry.Skein.DiskDensity.Refinement
import OAI.Geometry.Skein.DiskEnhancement.DiagramLifts
import OAI.Geometry.Skein.DiskEnhancement.ParameterFamilies
import OAI.Geometry.Skein.DiskEnhancement.RectangleOperations

/-!
Compatible vertical and horizontal lifts combine into an action on rectangular layouts.
-/

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open CouponArray SpatialAlgebra

variable {v : ArrayAction} {S : HorizontalSystem v} {P Q : Topology.Prism}

/-- Note-level bar operations. -/
def rectangularOperations (v : ArrayAction) (P : Topology.Prism) :
    RectangleOperations v (ordinarySyntax v P) where
  rectangle := v.induce
  atSet := v.used
  inert e hf i j h _ := (v.inert e i j hf h).choose_spec
  seq e e' j d := v.seq e e' d j

lemma ordinaryPullback_draw (v : ArrayAction) (r : Q ⟶ P) :
    (ordinaryPullback v r).OnRectangleOperations (rectangularOperations v P)
      (rectangularOperations v Q) :=
  fun _ _ _ _ _ e j => (v.pull e r j).symm

lemma chord_alone (P : Topology.Prism) :
    (DisjointTuple.alone 1).horizontalBar = (HorizontalBar.id (Disk P) 1) :=
  HorizontalBar.ext (Incidence.ext (fun _ _ => iff_of_true trivial (Subsingleton.elim ..))
    (fun _ _ _ _ => rfl))

abbrev binaryContraction (P : Topology.Prism) : VerticalMap P 2 1 :=
  ((binarySubdivision .half).stationary P).verticalBar

lemma binaryStack_binaryContraction (P : Topology.Prism) :
    binaryStack P = vertical 1 (binaryContraction P) :=
  Bar.ext (chord_alone P) rfl

abbrev composableColumn {x y z : VertexLabel P} (p : Feasible x y) (q : Feasible y z) :
    VerticalColumn P 2 :=
  column (stackInputs p q) 0

lemma all_duos (s : VerticalColumn P 2) :
    ∃ x y z, ∃ p : Feasible x y, ∃ q : Feasible y z, composableColumn p q = s :=
  ⟨_, _, _, s.feasible 0, s.feasible 1, VerticalColumn.ext (by funext i; fin_cases i <;> rfl)⟩

lemma RectangleOperations.rectangle_heq {D : OperationSyntax P} (A : RectangleOperations v D)
    {a b : ArrayIdx} {f g : BarFamily P a b} {x y z}
    (e : v.Acts f x y) (e' : v.Acts g x z) (j : Cell b) (h : f = g) :
    HEq (A.rectangle e j) (A.rectangle e' j) := by
  cases h; cases e; cases e'; rfl

variable [IntervalOperations]

lemma HorizontalSystem.stackLayout (S : HorizontalSystem v) : StackLayout v := by
  refine ⟨fun p q => ?_⟩
  rw [binaryStack_binaryContraction]
  apply S.acts.mpr
  intro j
  change S.push (.id ..) _ = _
  rw [S.push_id]; fin_cases j <;> rfl

lemma RectangleOperations.rectangle_binaryContraction {D : OperationSyntax P}
    (A : RectangleOperations v D) (S : HorizontalSystem v)
    {x y z : VertexLabel P} (p : Feasible x y) (q : Feasible y z) :
    A.rectangle (S.play_cut (composableColumn p q) (binaryContraction P)) (0, 0) =
      A.rectangle (S.stackLayout.realizesStacking p q) (0, 0) :=
  eq_of_heq (A.rectangle_heq (S.play_cut (composableColumn p q) (binaryContraction P))
      (S.stackLayout.realizesStacking p q)
    (0, 0) (binaryStack_binaryContraction P).symm)

variable {k l m n : ℕ}
variable {C : CylinderAlgebra .bare} {o : PrismExtension C} {X Y : VerticalEvaluation o}

namespace HorizontalSystem

abbrev horizontalTerm (S : HorizontalSystem v) {f : HorizontalMap P k l} {p q}
    (e : S.Shifts f p q) (j : Fin l) : Operation p.face (q.face j) :=
  ((rectangularOperations v P).horizontalOps S).row e j

abbrev verticalTerm (S : HorizontalSystem v) (s : VerticalColumn P m) (u : VerticalMap P m n)
    (j : Fin n) :
    Operation s.face ((s.cut u).face j) :=
  ((rectangularOperations v P).verticalOps S).col s u j

omit [IntervalOperations] in
lemma horizontalTerm_pull {f : HorizontalMap P k l} {p q} (e : S.Shifts f p q)
    (j : Fin l) (r : Q ⟶ P) :
    (S.horizontalTerm e j).pull r = S.horizontalTerm (e.pull r) j :=
  (ordinaryPullback_draw v r).feasibleFamily S e j

end HorizontalSystem

def BinaryAgreement (B : VerticalOperations (enhancedSyntax X P)) : Prop :=
  ∀ (s : VerticalColumn P 2) (F : LaxLabels.{1} MarkedDG)
    (a : ∀ i, F.obj (X.cat (s.face i))),
    (enhancedSyntax X P).read F (B.col s (binaryContraction P) 0) a =
      F.map (X.composeVertical (s.feasible 0) (s.feasible 1)) (F.pair (a 0) (a 1))

structure VerticalAction (S : HorizontalSystem v) (X : VerticalEvaluation o) where
  ops (P : Topology.Prism) : VerticalOperations (enhancedSyntax X P)
  realizes {P : Topology.Prism} : (realizationRelation v X P).OnVerticalOps ((rectangularOperations v P).verticalOps S) (ops P)
  pull {P Q : Topology.Prism} (r : Q ⟶ P) : (compatibleMap (X.pullbackMap r)).OnVerticalOps (ops P) (ops Q)
  binaryAgreement {P : Topology.Prism} : BinaryAgreement (ops P)

structure HorizontalAction (S : HorizontalSystem v) (X : VerticalEvaluation o) where
  ops (P : Topology.Prism) : HorizontalOperations S (enhancedSyntax X P)
  realizes {P : Topology.Prism} : (realizationRelation v X P).OnFeasibleFamily ((rectangularOperations v P).horizontalOps S) (ops P)
  pull {P Q : Topology.Prism} (r : Q ⟶ P) : (compatibleMap (X.pullbackMap r)).OnFeasibleFamily (ops P) (ops Q)

def Interchange (B : VerticalAction S X) (H : HorizontalAction S X) : Prop :=
  ∀ P, InterchangeAt (B.ops P) (H.ops P)

structure RectangleAction (S : HorizontalSystem v) (X : VerticalEvaluation o) where
  ops (P : Topology.Prism) : RectangleOperations v (enhancedSyntax X P)
  realizes {P : Topology.Prism} : (realizationRelation v X P).OnRectangleOperations (rectangularOperations v P) (ops P)
  pull {P Q : Topology.Prism} (r : Q ⟶ P) : (compatibleMap (X.pullbackMap r)).OnRectangleOperations (ops P) (ops Q)
  binaryAgreement {P : Topology.Prism} : BinaryAgreement ((ops P).verticalOps S)

namespace RectangleAction

variable (A : RectangleAction S X)

def verticalAction : VerticalAction S X where
  ops P := (A.ops P).verticalOps S
  realizes := by intro P; exact A.realizes.verticalOps S
  pull r := (A.pull r).verticalOps S
  binaryAgreement := A.binaryAgreement

def horizontalAction : HorizontalAction S X where
  ops P := (A.ops P).horizontalOps S
  realizes := by intro P; exact A.realizes.feasibleFamily S
  pull r := (A.pull r).feasibleFamily S

lemma interchange : Interchange A.verticalAction A.horizontalAction :=
  fun P => (A.ops P).comparisonMap S

end RectangleAction

def Interchange.rectangleAction {B : VerticalAction S X} {H : HorizontalAction S X}
    (d : Interchange B H) :
    RectangleAction S X where
  ops P := (d P).rectangleOperations
  realizes := by
    intro P; apply OperationSyntax.PullbackMap.onRectangleOperations_of S
    · intro k l f p q e j; rw [InterchangeAt.row]; exact H.realizes e j
    · intro m n s u j; rw [InterchangeAt.col]; exact B.realizes s u j
  pull r := by
    apply OperationSyntax.PullbackMap.onRectangleOperations_of S
    · intro k l f p q e j; rw [InterchangeAt.row, InterchangeAt.row]; exact H.pull r e j
    · intro m n s u j; rw [InterchangeAt.col, InterchangeAt.col]; exact B.pull r s u j
  binaryAgreement := by
    intro _ s F a; rw [InterchangeAt.col]; exact B.binaryAgreement s F a

lemma enhancedSyntax_select (X : VerticalEvaluation o) {I : Type} [Finite I] (x : I → EdgeColor P)
    {c} (i : I) (h : x i = c) :
    (enhancedSyntax X P).select x i h =
      ((X.tensorFamily x).var i).post (eqToHom (congrArg X.cat h)) := by
  subst c
  apply SupportedMap.ext_evalLabels
  intro F a
  rw [SupportedMap.post_evalLabels, eqToHom_refl, F.map_id]
  rfl

namespace RectangleAction
variable (A : RectangleAction S X)

lemma realizes_rectangle {a b : ArrayIdx} {f : BarFamily P a b} {x y}
    (e : v.Acts f x y) (j : Cell b) :
    DiskEnhancement.Realizes X (v.induce e j) ((A.ops P).rectangle e j) :=
  A.realizes e j

/-- The corresponding chart. -/
def chart : TracedAlgebra v o where
  image := {
    toEnhancedFamily := X.toEnhancedFamily
    barAction e j := (A.ops _).rectangle e j
    scope e j := (A.ops _).atSet e j
    obj e j s := (A.realizes_rectangle e j).onLabels s
    inert e i j hf h t := ((A.ops _).inert e hf h t).trans (enhancedSyntax_select X _ _ t)
    pull_barAction e r j := A.pull r e j
    seq e d _ j := (A.ops _).seq e d j ((A.ops _).disjointInputs e)
  }
  trace := X.cohomologyIdentification
  preservesBarTrace := by
    intro P a b f x y e j s i p
    have h := (A.realizes_rectangle e j).partialMap s i p
    exact (congrArg (· ≫ X.cohomologyIdentification.link (y.edgeColor j)) h).trans
      (X.mirror_link _)

end RectangleAction

lemma RectangleOperations.read_binaryContraction {D : OperationSyntax P}
    (A : RectangleOperations v D) (S : HorizontalSystem v)
    {x y z : VertexLabel P} (p : Feasible x y) (q : Feasible y z)
    (t : D.test) (a : ∀ i, D.val t ((composableColumn p q).face i)) :
    D.read t ((A.verticalOps S).col (composableColumn p q) (binaryContraction P) 0) a =
      D.read t (A.rectangle (S.stackLayout.realizesStacking p q) (0, 0)) (fun i => a i.2) := by
  refine (A.read_col S _ _ _ _ _).trans ?_
  unfold evalRectangle
  rw [rectangle_binaryContraction A S]

def HorizontalSystem.install (S : HorizontalSystem v) (A : TracedAlgebra v o) (P : Topology.Prism) :
    RectangleOperations v (enhancedSyntax (S.stackLayout.verticalEvaluation A) P) where
  rectangle := A.image.barAction
  atSet := A.image.scope
  inert e hf i j h t :=
    (A.image.inert e i j hf h t).trans (enhancedSyntax_select (S.stackLayout.verticalEvaluation A) _ _ t).symm
  seq e d _ _ := A.image.seq e d (A.image.disjointUses e) _

def HorizontalSystem.rectangleAction (S : HorizontalSystem v) (A : TracedAlgebra v o) :
    RectangleAction S (S.stackLayout.verticalEvaluation A) where
  ops := S.install A
  realizes := by intro _ _ _ _ _ _ e j; exact Realizes.from_chart S.stackLayout A e j
  pull := by intro _ _ r _ _ _ _ _ e j; exact A.image.pull_barAction e r j
  binaryAgreement := by
    intro P s F a
    obtain ⟨_, _, _, p, q, rfl⟩ := all_duos s
    exact ((S.install A P).read_binaryContraction S p q F a).trans
      ((A.image.barAction (S.stackLayout.realizesStacking p q) _).double_evalLabels
        (S.stackLayout.cuts A.image p q) F (fun i => a i.2)).symm

namespace RectangleAction
variable (A : RectangleAction S X)

lemma half {x y z : VertexLabel P} (p : Feasible x y) (q : Feasible y z) :
    S.stackLayout.half A.chart.image p q = X.composeVertical p q := by
  apply Multimap.pair_ext
  intro F a b
  let s := composableColumn p q
  let w : ∀ i, F.obj (X.cat (s.face i)) :=
    Fin.cases a (Fin.cases b (fun i => Fin.elim0 i))
  exact ((A.chart.image.barAction (S.stackLayout.realizesStacking p q) _).double_evalLabels
    (S.stackLayout.cuts A.chart.image p q) F (fun i => w i.2)).trans
    (((A.ops P).read_binaryContraction S p q F w).symm.trans
      (A.binaryAgreement s F w))

def toBaseChangeMap (D : RectangleAction S Y)
    (n : TestIso (fun e => StackGenerator _ _ e) A.chart D.chart) :
    BaseChangeMap X Y (𝟙 Topology.Prism.unit) where
  app := n.app
  «over» c := (S.stackLayout.baseChangeMap n).over c
  composeVertical p q := by
    rw [← A.half, ← D.half]
    exact (S.stackLayout.baseChangeMap n).composeVertical p q

def PreservesRectangles (D : RectangleAction S Y) (f : NaturalComparison X Y) : Prop :=
  ∀ P : Topology.Prism, (compatibleMap (f.baseChangeMap P)).OnRectangleOperations (A.ops P)
    (D.ops P)

lemma preservesRectangles (D : RectangleAction S Y) (f : NaturalComparison X Y)
    (row : ∀ P, (compatibleMap (f.baseChangeMap P)).OnFeasibleFamily (A.horizontalAction.ops P)
        (D.horizontalAction.ops P))
    (col : ∀ P, (compatibleMap (f.baseChangeMap P)).OnVerticalOps (A.verticalAction.ops P)
        (D.verticalAction.ops P)) :
    A.PreservesRectangles D f :=
  fun P => OperationSyntax.PullbackMap.onRectangleOperations_of S (row P) (col P)

lemma recognized (lock : X.UniquelyDetermined)
    (comp : ∀ {Y : VerticalEvaluation o} (D : RectangleAction S Y) (f : NaturalComparison X Y),
        A.PreservesRectangles D f) :
    Recognizable (fun e => StackGenerator _ _ e) A.chart where
  rigid n c := by
    refine (lock.unique (A.toBaseChangeMap A n) (X.pullbackMap _) c).trans ?_
    exact X.pull_id c
  extends_to T n := by
    obtain ⟨f⟩ := NaturalComparison.extend (A.toBaseChangeMap (S.rectangleAction T) n) lock
    have h := comp (S.rectangleAction T) f
    exact ⟨⟨f.base, fun e j => h _ e j⟩, f.over⟩

end RectangleAction

namespace VerticalAction

variable (B : VerticalAction S X)

abbrev verticalMap (s : VerticalColumn P m) (u : VerticalMap P m n) (j : Fin n) :
    X.supportedMap s.face ((s.cut u).face j) :=
  (B.ops P).col s u j

lemma realizes_verticalMap (s : VerticalColumn P m) (u : VerticalMap P m n) (j : Fin n) :
    DiskEnhancement.Realizes X (S.verticalTerm s u j) (B.verticalMap s u j) :=
  B.realizes s u j

lemma inputSupport (s : VerticalColumn P m) (u : VerticalMap P m n) (j : Fin n) :
    (B.verticalMap s u j).support = {i | u.hit i j} :=
  (B.ops P).atSet ..

lemma compatibleMap_verticalMap (r : Q ⟶ P) (s : VerticalColumn P m) (u : VerticalMap P m n)
    (j : Fin n) :
    (X.pullbackMap r).Fits (B.verticalMap s u j) (B.verticalMap (s.pull r) (u.pull r) j) :=
  B.pull r s u j

lemma binaryContraction_bisects (s : VerticalColumn P 2) :
    DisjointUnion (B.verticalMap s (binaryContraction P) 0).support {0} {1} := by
  rw [B.inputSupport]
  refine ⟨by rw [Set.disjoint_singleton]; decide, Set.ext fun i => iff_of_true ?_ trivial⟩
  fin_cases i
  · exact .inl rfl
  · exact .inr rfl

lemma binaryContraction_double (s : VerticalColumn P 2) :
    (B.verticalMap s (binaryContraction P) 0).double (B.binaryContraction_bisects s) =
      X.composeVertical (s.feasible 0) (s.feasible 1) := by
  apply Multimap.pair_ext
  intro F a b
  let w : ∀ i, F.obj (X.cat (s.face i)) :=
    Fin.cases a (Fin.cases b (fun i => Fin.elim0 i))
  exact ((B.verticalMap s (binaryContraction P) 0).double_evalLabels (B.binaryContraction_bisects s)
      F w).trans
    (B.binaryAgreement s F w)

universe w

lemma binaryContraction_evalLabels (s : VerticalColumn P 2) (F : LaxLabels.{w} MarkedDG)
    (a : ∀ i, F.obj (X.cat (s.face i))) :
    (B.verticalMap s (binaryContraction P) 0).evalLabels F a =
      F.map (X.composeVertical (s.feasible 0) (s.feasible 1)) (F.pair (a 0) (a 1)) := by
  rw [← B.binaryContraction_double, SupportedMap.double_evalLabels]

include B in
lemma binaryContraction_onNames (s : VerticalColumn P 2) (a : ∀ i, ObjectFamily (s.face i)) :
    (S.verticalTerm s (binaryContraction P) 0).evaluate a =
      (X.composeVertical (s.feasible 0) (s.feasible 1)).obj (a 0, a 1) :=
  ((B.realizes_verticalMap ..).onLabels a).symm.trans (B.binaryContraction_evalLabels s
      MarkedDG.objectLabels a)

end VerticalAction

namespace HorizontalAction

variable (H : HorizontalAction S X) {f : HorizontalMap P k l} {p : HorizontalRow P k}
  {q : HorizontalRow P l}

abbrev rowOperation (e : S.Shifts f p q) (j : Fin l) : X.supportedMap p.face (q.face j) :=
  (H.ops P).row e j

lemma realizes_rowOperation (e : S.Shifts f p q) (j : Fin l) :
    DiskEnhancement.Realizes X (S.horizontalTerm e j) (H.rowOperation e j) :=
  H.realizes e j

lemma compatibleMap_rowOperation (r : Q ⟶ P) (e : S.Shifts f p q) (j : Fin l) :
    (X.pullbackMap r).Fits (H.rowOperation e j) (H.rowOperation (e.pull r) j) :=
  H.pull r e j

end HorizontalAction

end

end OAI.Geometry.Skein.DiskEnhancement

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open CouponArray SpatialAlgebra

variable {P Q : Topology.Prism} {k l m n : ℕ}

/-- Induction principle on vertical placements. -/
def GeneratedByBinary : Prop :=
  ∀ (P : Topology.Prism) (M : (m n : ℕ) → VerticalMap P m n → Prop),
  (∀ {m n} (u : VerticalMap P m n), u.Inert → M _ _ u) →
  (∀ {m} (v : HeightTuple P m), m ≤ 2 → M _ _ v.verticalBar) →
  (∀ {k m n} (u : VerticalMap P k m) (w : VerticalMap P m n), M _ _ u → M _ _ w → M _ _ (u.seq w)) →
  (∀ {m n} (u : VerticalMap P m n), (∀ j, M _ _ (u.seq (.one _ j))) → M _ _ u) →
  ∀ m n u, M m n u

def ConnectedSubdivisions : Prop :=
  ∀ {m : ℕ} (x y : HeightTuple Topology.Prism.unit m),
    ∃ P, ∃ i j : Topology.Prism.unit ⟶ P, ∃ p : HeightTuple P m, p.pull i = x ∧ p.pull j = y

def ConnectedDiskPlacements : Prop :=
  ∀ {m : ℕ} (x y : DiskTuple Topology.Prism.unit (Fin m)),
    ∃ P, ∃ i j : Topology.Prism.unit ⟶ P, ∃ p : DiskTuple P (Fin m), p.pull i = x ∧ p.pull j = y

/-- Names can be completed through any vertex. -/
def SurjectiveEvaluation : Prop :=
  ∀ {P : Topology.Prism} (r : Topology.Prism.unit ⟶ P) (c : EdgeColor P),
    Function.Surjective (fun x : ObjectFamily c => x.pull r)

variable [IntervalOperations]
variable {C : CylinderAlgebra .bare} {o : PrismExtension C}
variable {X Y : VerticalEvaluation o} {v : ArrayAction} {S : HorizontalSystem v}

def CommutesAt (B : VerticalAction S X) (H : HorizontalAction S X) (u : VerticalMap P m n) : Prop :=
  ∀ ⦃k l : ℕ⦄ ⦃f : HorizontalMap P k l⦄ ⦃x y⦄ (e : v.Acts (horizontal f m) x y)
    (t : (enhancedSyntax X P).test) (s : InputValues (enhancedSyntax X P) t x),
    (H.ops P).horizontalMap (S.trim_wide e u) t ((B.ops P).evalVertical x u t s) =
      (B.ops P).evalVertical y u t ((H.ops P).horizontalMap e t s)

def BinaryInterchange (B : VerticalAction S X) (H : HorizontalAction S X) : Prop :=
  ∀ P, CommutesAt B H (binaryContraction P)

/-- Interchange and vertical compatibility via the half. -/
structure InterchangeCriterion (S : HorizontalSystem v) (o : PrismExtension C) : Prop where
  interchange {X : VerticalEvaluation o} (B : VerticalAction S X) (H : HorizontalAction S X) :
    BinaryInterchange B H → Interchange B H
  compatibleMap {X Y : VerticalEvaluation o} (f : NaturalComparison X Y) (B : VerticalAction S X) (D : VerticalAction S Y) (P : Topology.Prism) :
    (compatibleMap (f.baseChangeMap P)).OnVerticalOps (B.ops P) (D.ops P)

variable {d : ComposableRelation} {x y : d.R}

abbrev InputTuple (k : ℕ) (d : ComposableRelation) (P : Topology.Prism) := InputDiagrams (Fin k) d P

abbrev InputTuple.boundaryTuples (u : InputTuple k d P) (x : d.R) : BoundaryTuple P k :=
  fun i => (u i).boundary x

def InputTuple.horizontalRow (u : InputTuple k d P) (p : d.Related x y) : HorizontalRow P k :=
  ⟨u.boundaryTuples x, u.boundaryTuples y, fun i => (u i).ok p⟩

namespace HorizontalSystem

structure TransportsDiagram (S : HorizontalSystem v) (f : HorizontalMap P k l)
    (u : InputTuple k d P)
    (w : InputTuple l d P) : Prop where
  move (x : d.R) : S.push f (u.boundaryTuples x) = w.boundaryTuples x

variable {f : HorizontalMap P k l} {u : InputTuple k d P} {w : InputTuple l d P}

omit [IntervalOperations] in
lemma TransportsDiagram.shifts (e : S.TransportsDiagram f u w) (p : d.Related x y) :
    S.Shifts f (u.horizontalRow p) (w.horizontalRow p) :=
  ⟨e.move _, e.move _⟩

def TransportsDiagram.operationDiagram (e : S.TransportsDiagram f u w) (j : Fin l) :
    OperationDiagram u (w j) where
  relatedOperation p := S.horizontalTerm (e.shifts p) j

end HorizontalSystem

def HasOutputLifts (S : HorizontalSystem v) (X : VerticalEvaluation o) (f : HorizontalMap P k l)
    (u : InputTuple k d P) :
    Prop :=
  ∃ w, ∃ e : S.TransportsDiagram f u w, ∀ j, HasFullRealization X (e.operationDiagram j)

structure BasicHorizontalLifts (S : HorizontalSystem v) (X : VerticalEvaluation o) : Prop where
  nullary (a : DiskTuple Topology.Prism.unit (Fin 0)) (d : ComposableRelation) (u : InputTuple 0 d Topology.Prism.unit) :
    HasOutputLifts S X a.horizontalBar u
  binary : ∃ a : DiskTuple Topology.Prism.unit (Fin 2),
    ∀ (d : ComposableRelation) (u : InputTuple 2 d Topology.Prism.unit),
      ∃ P, ∃ i j : Topology.Prism.unit ⟶ P, ∃ u' : InputTuple 2 d P,
        u'.pull i = u ∧ HasOutputLifts S X a.horizontalBar (u'.pull j)

/-- Horizontal full faithfulness. -/
def LiftableAcross (H : HorizontalAction S X) : Prop :=
  ∀ ⦃P : Topology.Prism⦄ ⦃k l : ℕ⦄ ⦃f : HorizontalMap P k l⦄ ⦃p q⦄
    (e : S.Shifts f p q) (j : Fin l), MarkedDG.QuasiFullyFaithful (H.rowOperation e j).map

/-- Output of horizontal generation. -/
structure LocalInterchange (B : VerticalAction S X) (H : HorizontalAction S X) : Prop where
  binaryInterchange : BinaryInterchange B H
  liftableAcross : LiftableAcross H
  compatibleMap {Y : VerticalEvaluation o} (f : NaturalComparison X Y) (B' : VerticalAction S Y) (H' : HorizontalAction S Y)
    (ok : BinaryInterchange B' H') (P : Topology.Prism) :
    (compatibleMap (f.baseChangeMap P)).OnFeasibleFamily (H.ops P) (H'.ops P)

end

end OAI.Geometry.Skein.DiskEnhancement

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open CouponArray SpatialAlgebra

variable {P Q : Topology.Prism} {v : ArrayAction} {S : HorizontalSystem v}
variable {d : ComposableRelation} {k l m : ℕ} {f : HorizontalMap P k l}
variable {u : InputTuple k d P} {w : InputTuple l d P}

namespace HorizontalSystem

def post (S : HorizontalSystem v) (f : HorizontalMap P k l) (u : InputTuple k d P) :
    InputTuple l d P :=
  fun j => ⟨fun x => S.push f (u.boundaryTuples x) j,
    fun p => S.moves_feasibleFamily f (u.horizontalRow p).slits j⟩

theorem sent (S : HorizontalSystem v) (f : HorizontalMap P k l) (u : InputTuple k d P) :
    S.TransportsDiagram f u (S.post f u) :=
  ⟨fun _ => rfl⟩

theorem pushDiagram_pick (S : HorizontalSystem v) (r : Fin l ↪ Fin k) (u : InputTuple k d P) :
    S.TransportsDiagram (.pick _ r) u (u ∘ r) :=
  ⟨fun _ => S.pick ..⟩

namespace TransportsDiagram

theorem uniq (e : S.TransportsDiagram f u w) {w'} (e' : S.TransportsDiagram f u w') : w = w' :=
  funext fun _ => BoundaryDiagram.ext fun x => congrFun ((e.move x).symm.trans (e'.move x)) _

variable {g : HorizontalMap P l m} {w' : InputTuple m d P}

theorem seq (e : S.TransportsDiagram f u w) (e' : S.TransportsDiagram g w w') :
    S.TransportsDiagram (f.seq g) u w' :=
  ⟨fun x => by rw [S.seq, e.move, e'.move]⟩

theorem pull (e : S.TransportsDiagram f u w) (r : Q ⟶ P) :
    S.TransportsDiagram (f.pull r) (u.pull r) (w.pull r) :=
  ⟨fun x => (S.pull f (u.boundaryTuples x) r).trans (congrArg (·.pull r) (e.move x))⟩

theorem inputSupport (e : S.TransportsDiagram f u w) (j : Fin l) :
    (e.operationDiagram j).InputSupport {i | f.hit i j} :=
  fun p => ((rectangularOperations v P).horizontalOps S).atSet (e.shifts p) j

theorem disjointInputs (e : S.TransportsDiagram f u w) :
    OperationDiagram.DisjointInputs e.operationDiagram :=
  fun p => ((rectangularOperations v P).horizontalOps S).disjointInputs (e.shifts p)

theorem operationDiagram_pick (S : HorizontalSystem v) (r : Fin l ↪ Fin k) (u : InputTuple k d P)
    (j : Fin l) :
    (S.pushDiagram_pick r u).operationDiagram j = .var u (r j) :=
  OperationDiagram.ext fun _ _ p =>
    ((rectangularOperations v P).horizontalOps S).inert ((S.pushDiagram_pick r u).shifts p)
      ⟨_, rfl⟩ (i := r j) (j := j) rfl rfl

theorem operationDiagram_seq (e : S.TransportsDiagram f u w) (e' : S.TransportsDiagram g w w')
    (j : Fin m) :
    (e.seq e').operationDiagram j = (e'.operationDiagram j).sub _ e.disjointInputs :=
  OperationDiagram.ext fun _ _ p =>
    ((rectangularOperations v P).horizontalOps S).seq (e.shifts p) (e'.shifts p) j
      (((rectangularOperations v P).horizontalOps S).disjointInputs (e.shifts p))

theorem operationDiagram_pull (e : S.TransportsDiagram f u w) (j : Fin l) (r : Q ⟶ P) :
    (e.operationDiagram j).pull r = (e.pull r).operationDiagram j :=
  OperationDiagram.ext fun _ _ p => horizontalTerm_pull (e.shifts p) j r

end TransportsDiagram

end HorizontalSystem

variable [IntervalOperations]
variable {C : CylinderAlgebra .bare} {o : PrismExtension C}
variable {X Y : VerticalEvaluation o}

theorem HasOutputLifts.over (h : HasOutputLifts S X f u) (e : S.TransportsDiagram f u w)
    (j : Fin l) :
    HasFullRealization X (e.operationDiagram j) := by
  obtain ⟨w', e', h⟩ := h
  cases e.uniq e'
  exact h j

namespace HorizontalGeneration
open HorizontalSystem.TransportsDiagram

theorem pick (S : HorizontalSystem v) (X : VerticalEvaluation o)
    (r : Fin l ↪ Fin k) (u : InputTuple k d P) : HasOutputLifts S X (.pick _ r) u :=
  ⟨_, S.pushDiagram_pick r u, fun j => by rw [operationDiagram_pick]; exact HasFullRealization.var u (r j)⟩

theorem seq {g : HorizontalMap P l m} (h : HasOutputLifts S X f u)
    (k : ∀ w : InputTuple l d P, HasOutputLifts S X g w) :
    HasOutputLifts S X (f.seq g) u := by
  obtain ⟨w, e, h⟩ := h
  obtain ⟨w', e', k⟩ := k w
  refine ⟨_, e.seq e', fun j => ?_⟩
  rw [operationDiagram_seq]
  exact (k j).sub h

theorem scan (h : ∀ j, HasOutputLifts S X (f.seq (.one _ j)) u) : HasOutputLifts S X f u := by
  let e := S.sent f u
  refine ⟨_, e, fun j => ?_⟩
  let r : Fin 1 ↪ Fin l := ⟨fun _ => j, fun _ _ _ => Subsingleton.elim ..⟩
  have t := (h j).over (e.seq (S.pushDiagram_pick r _)) 0
  erw [e.operationDiagram_seq (S.pushDiagram_pick r _), operationDiagram_pick] at t
  have b : (OperationDiagram.var (S.post f u) j).sub _ e.disjointInputs = e.operationDiagram j :=
    OperationDiagram.ext fun _ _ p => Operation.var_sub j (fun i => (e.operationDiagram i).relatedOperation p) (e.disjointInputs p)
  rw [← b]
  exact t

end HorizontalGeneration

end

end OAI.Geometry.Skein.DiskEnhancement

/-! ## Generation of vertical placements -/

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CouponArray CylinderReparam
variable {P : Topology.Prism} {n : ℕ}

lemma connectedSubdivisions : ConnectedSubdivisions := by
  intro n a b
  let Q := Topology.Prism.unit.prod Topology.Prism.interval
  let x := a.pull (Topology.Prism.fst _ Topology.Prism.interval)
  let y := b.pull (Topology.Prism.fst _ Topology.Prism.interval)
  let p : HeightTuple Q n :=
    { get := fun i => heightMap (Topology.Prism.snd _ _) (x.get i) (y.get i)
      ordered := fun h q => Interval.slide_le (x.ordered h q) (y.ordered h q) _ }
  refine ⟨Q, Topology.Prism.onLeft _ 0, Topology.Prism.onLeft _ 1, p, ?_, ?_⟩
  · exact OrderedTuple.ext fun i => PlacementFamily.ext fun q =>
      Interval.slide_zero ((a.get i).get q) ((b.get i).get q)
  · exact OrderedTuple.ext fun i => PlacementFamily.ext fun q =>
      Interval.slide_one ((a.get i).get q) ((b.get i).get q)

namespace VerticalGeneration

open LittleDisks FramedFamily Cylinder Manifold.Gluing

lemma exists_above (a : Height P) (h : ∀ p, (a.get p).hi < 1) :
    ∃ b : Height P, ∀ p, (b.get p).lo = (a.get p).hi ∧ (b.get p).hi = 1 := by
  have hx p := (a.get p).neg_one_le_lo.trans (a.get p).lo_lt_hi.le
  let b (p : P) :=
    LittleDisk.interval (hx p) le_rfl (h p)
  refine ⟨⟨b, (interval_plotFilter P.cell).mpr ?_⟩, fun p =>
    ⟨LittleDisk.lo_interval (hx p) le_rfl (h p), LittleDisk.hi_interval (hx p) le_rfl (h p)⟩⟩
  filter_upwards [height_plotFilter a] with w aw t ht
  let hi (x : w.P.X) := (a.get (w.r x)).hi
  have hh : SmoothGermWithin w.P (vec ℝ) hi w.s t := by
    simp only [hi, Homothety.hi_eq]
    exact (aw t ht).c.add (aw t ht).r
  have one : SmoothGermWithin w.P (vec ℝ) (fun _ => (1 : ℝ)) w.s t :=
    (smoothAt_const _).smoothGermWithin
  have half {f : w.P.X → ℝ} (hf : SmoothGermWithin w.P (vec ℝ) f w.s t) :
      SmoothGermWithin w.P (vec ℝ) (fun x => f x / 2) w.s t := by
    simp only [div_eq_mul_inv]
    exact hf.mul (smoothAt_const _).smoothGermWithin
  exact ⟨half (hh.add one), half (one.sub hh)⟩

lemma cancel {a b c : Height P} (h : away (c * a) (c * b)) :
    away a b := by
  intro p
  apply (c.get p).mono.le_iff_le.mp
  rw [← LittleDisk.hi_mul, ← LittleDisk.lo_mul]
  exact h p

/-- Geometric factorization over a given vertex cut. -/
lemma carve {k : ℕ} (s : HeightTuple P n) (t : HeightTuple P k)
    (v : Vertex k → Vertex n) (hv : Monotone v)
    (v0 : v 0 = 0) (v1 : v (Fin.last k) = Fin.last n)
    (h : ∀ i j, Over v i j → ∃ a, t.get j * a = s.get i) :
    ∃ g : VerticalMap P n k, g.vertex = v ∧ g.seq t.verticalBar = s.verticalBar := by
  choose a ha using h
  let g : VerticalMap P n k :=
    { hit := Over v
      right_unique := Over.right hv
      put := fun w => a _ _ w
      vertex := v
      mono := hv
      span := fun _ _ => Iff.rfl
      ordered_placements := by
        intro i i' j w w' lt
        apply cancel (c := t.get j)
        rw [ha, ha]
        exact s.ordered lt }
  have vertices : (g.seq t.verticalBar).vertex = s.verticalBar.vertex := by
    funext j
    fin_cases j
    · exact v0
    · exact v1
  refine ⟨g, rfl, VerticalBar.ext (Incidence.ext ?_ ?_) vertices⟩
  · intro i j
    rw [VerticalBar.span, VerticalBar.span, vertices]
  · rintro i l ⟨j, w, e⟩ _
    exact (Incidence.put_comp w e).trans (ha i j w)

def width (u : VerticalMap P n 1) :=
  (u.vertex (Fin.last 1)).val - (u.vertex 0).val

lemma cut (s : HeightTuple P (n+2)) :
    ∃ t : HeightTuple P 2, ∃ g : VerticalMap P (n+2) 2,
      g.seq t.verticalBar = s.verticalBar ∧ ∀ j, width (g.seq (.one _ j)) < n+2 := by
  obtain ⟨b, hb⟩ := exists_above (s.get 0) (by
    intro p
    let j := (0 : Fin (n+1)).succ
    have h : ((s.get 0).get p).hi ≤ ((s.get j).get p).lo :=
      s.ordered (show 0 < j from Nat.zero_lt_succ _) p
    exact h.trans_lt (((s.get j).get p).lo_lt_hi.trans_le ((s.get j).get p).hi_le_one))
  let t : HeightTuple P 2 :=
    { get := Fin.cases (s.get 0) (fun _ => b)
      ordered := by
        intro i j lt p
        obtain rfl : i = 0 := Fin.ext (show i.val = 0 by omega)
        obtain rfl : j = 1 := Fin.ext (show j.val = 1 by omega)
        exact (hb p).1.symm.le }
  let mid : Vertex (n+2) := ⟨1, by omega⟩
  let v : Vertex 2 → Vertex (n+2) :=
    Fin.cases 0 (Fin.cases mid (fun _ => Fin.last _))
  have hv : Monotone v := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · exact Fin.zero_le _
    · exact Fin.le_last _
  have h (i j) (w : Over v i j) : ∃ a, t.get j * a = s.get i := by
    fin_cases j
    · have hi : i.val < 1 := w.2
      obtain rfl : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi))
      exact ⟨1, mul_one _⟩
    · have hi : 0 < i := w.1
      apply DiskDensity.height_factor (b := b)
      intro p
      rw [Homothety.closedBall_real, Homothety.closedBall_real, (hb p).1, (hb p).2]
      exact Set.Icc_subset_Icc (s.ordered hi p) ((s.get i).get p).hi_le_one
  obtain ⟨g, hg, e⟩ := carve s t v hv rfl rfl h
  refine ⟨t, g, e, fun j => ?_⟩
  change (g.vertex j.succ).val - (g.vertex j.castSucc).val < _
  rw [hg]
  fin_cases j
  · change 1 < n+2
    omega
  · change n+2-1 < n+2
    omega

lemma exists_inert_factorization (u : VerticalMap P n 1) :
    ∃ m, ∃ p : VerticalMap P n m, ∃ s : HeightTuple P m,
      m = width u ∧ p.Inert ∧ p.seq s.verticalBar = u := by
  obtain ⟨m, p, u, hp, full, rfl⟩ := u.trim
  obtain ⟨z, l⟩ := (u.full_iff).mp full
  have hit (i) : u.hit i 0 := by
    obtain ⟨j, h⟩ := full i
    rw [Subsingleton.elim j 0] at h
    exact h
  let s : HeightTuple P m :=
    { get := fun i => u.put (hit i)
      ordered := u.ordered_placements _ _ }
  have e : s.verticalBar = u := by
    symm
    refine VerticalBar.ext (Incidence.ext ?_ ?_) ?_
    · intro i j
      obtain rfl := Subsingleton.elim j 0
      exact iff_of_true (hit i) trivial
    · intro i j
      obtain rfl := Subsingleton.elim j 0
      exact fun _ _ => rfl
    · funext j
      fin_cases j
      · exact z
      · exact l
  refine ⟨m, p, s, ?_, hp, congrArg _ e⟩
  obtain ⟨d, rfl⟩ := hp
  change m = d.x + (u.vertex (Fin.last 1)).val - (d.x + (u.vertex 0).val)
  rw [l, z]
  exact (Nat.add_sub_cancel_left _ _).symm

end VerticalGeneration
open VerticalGeneration

lemma generatedByBinary : GeneratedByBinary := by
  intro P M inert small seq each
  have all (m : ℕ) : ∀ s : HeightTuple P m, M _ _ s.verticalBar := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro s
      rcases m with _|_|n
      · exact small s (by decide)
      · exact small s (by decide)
      obtain ⟨t, g, e, lt⟩ := cut s
      rw [← e]
      refine seq _ _ (each g (fun j => ?_)) (small t le_rfl)
      obtain ⟨m, p, x, w, hp, f⟩ := exists_inert_factorization (g.seq (.one _ j))
      rw [← f]
      exact seq _ _ (inert _ hp) (ih m (w.trans_lt (lt j)) x)
  intro _ _ u
  refine each u fun j => ?_
  obtain ⟨m, p, s, _, hp, e⟩ := exists_inert_factorization (u.seq (.one _ j))
  rw [← e]
  exact seq _ _ (inert _ hp) (all m s)

end

end OAI.Geometry.Skein.DiskEnhancement
