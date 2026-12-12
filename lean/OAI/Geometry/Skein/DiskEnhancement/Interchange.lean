import OAI.Geometry.Skein.DiskEnhancement.RectangleAction

/-!
Interchange on binary steps extends to arbitrary rectangular composites.
-/

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open CouponArray SpatialAlgebra

namespace InterchangeTest

universe w

namespace Split

variable {I J K : Type} [Finite I] [Finite J] [Finite K]
variable (X : K → MarkedDG) {Y : I → MarkedDG} {Z : MarkedDG}
variable (σ : I → J → K)
variable (q : SupportedMap (IndexedTensor.choose Y).diagram Z)
variable (p : ∀ i, SupportedMap (IndexedTensor.choose (fun j => X (σ i j))).diagram (Y i))

def Separates : Prop := ∀ ⦃i i' j j'⦄, σ i j = σ i' j' → i = i' ∧ j = j'

variable (h : Separates σ)
include h

omit [Finite I] [Finite J] in
lemma safe (i : I) :
    SupportedMap.DisjointSupports (fun j => (IndexedTensor.choose X).var (σ i j)) := by
  intro j j' ne
  exact (IndexedTensor.choose X).var_decompose (fun e => ne (h e).2)

def leg (i : I) :=
  (IndexedTensor.choose _).substitute _ (safe X σ h i) (p i)

omit [Finite I] in
lemma disjointInputs : SupportedMap.DisjointSupports (leg X σ p h) := by
  intro i i' ne
  rw [leg, leg, IndexedTensor.substitute_support, IndexedTensor.substitute_support]
  simp only [Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
  exact fun _ _ _ _ => (IndexedTensor.choose X).var_decompose (fun e => ne (h e).1)

def flatten : SupportedMap (IndexedTensor.choose X).diagram Z :=
  (IndexedTensor.choose Y).substitute _ (disjointInputs X σ p h) q

lemma eval (F : LaxLabels.{w} MarkedDG) (a : ∀ k, F.obj (X k)) :
    (flatten X σ q p h).evalLabels F a =
      q.evalLabels F (fun i => (p i).evalLabels F (fun j => a (σ i j))) := by
  simp only [flatten, leg, SupportedMap.sub_evalLabels, SupportedMap.var_evalLabels]

end Split

variable [IntervalOperations]
variable {P Q R : Topology.Prism} {v : ArrayAction} {S : DiskEnhancement.HorizontalSystem v}
variable {C : CylinderAlgebra .bare} {o : PrismExtension C} {X Y : VerticalEvaluation o}
variable {a : ArrayIdx} {k l m n : ℕ}

abbrev EvalBoundary (X : VerticalEvaluation o) (F : LaxLabels.{w} MarkedDG) (x : Layout P a) :=
  ∀ i, F.obj (X.cat (x.edgeColor i))

variable {F : LaxLabels.{w} MarkedDG} {x : Layout P a}

def EvalBoundary.back (z : EvalBoundary X F x) (r : Q ⟶ P) : EvalBoundary X F (x.pull r) :=
  fun i => F.map (X.pull _ r) (z i)

lemma EvalBoundary.twice (z : EvalBoundary X F x) (r : Q ⟶ P) (s : R ⟶ Q) :
    (z.back r).back s = z.back (s ≫ r) := by
  funext i; unfold back; rw [X.pull_comp, F.map_comp]; rfl

lemma EvalBoundary.id (z : EvalBoundary X F x) : z.back (𝟙 P) = z := by
  funext i; unfold back; rw [X.pull_id, F.map_id]

def evalVertical (B : VerticalAction S X) (u : VerticalMap P a.2 n) (z : EvalBoundary X F x) :
    EvalBoundary X F (trim x u) :=
  fun j => (B.verticalMap (column x j.1) u j.2).evalLabels F (fun r => z (j.1, r))

variable (B : VerticalAction S X) (D : VerticalAction S Y)

lemma evalVertical_back (r : Q ⟶ P) (u : VerticalMap P a.2 n) (z : EvalBoundary X F x) :
    (evalVertical B u z).back r = evalVertical B (u.pull r) (z.back r) :=
  funext fun j => (B.compatibleMap_verticalMap r (column x j.1) u j.2).evalLabels F
    (fun i => z (j.1, i))

abbrev objectTest (v : ArrayAction) (P : Topology.Prism) : (ordinarySyntax v P).test := ⟨.name⟩

lemma evalVertical_names (u : VerticalMap P a.2 n) (z : EvalBoundary X MarkedDG.objectLabels x) :
    evalVertical B u z =
      ((rectangularOperations v P).verticalOps S).evalVertical x u (objectTest v P) z :=
  funext fun _ => (B.realizes_verticalMap ..).onLabels _

section
variable {F : LaxLabels.{1} MarkedDG}

lemma evalVertical_seq (u : VerticalMap P a.2 m) (w : VerticalMap P m n) (z : EvalBoundary X F x) :
    evalVertical B (u.seq w) z = evalVertical B w (evalVertical B u z) :=
  (B.ops P).evalVertical_seq x u w F z

lemma evalVertical_slice (d : Offset a.2 n) (z : EvalBoundary X F x) (j : Cell (a.1, n)) :
    evalVertical B (.slice _ d) z j = z (j.1, d.index j.2) := by
  change (enhancedSyntax X P).read F ((B.ops P).col (column x j.1) (.slice _ d) j.2)
    (fun i => z (j.1, i)) = _
  rw [(B.ops P).inert _ _ ⟨d, rfl⟩ (i := d.index j.2) rfl rfl, OperationSyntax.read_select]

lemma evalVertical_one (h : Fin a.2) (z : EvalBoundary X F x) (i : Fin a.1) :
    evalVertical B (.one _ h) z (i, 0) = z (i, h) :=
  evalVertical_slice B (.step h) z (i, 0)

end

/-- Horizontal operations, possibly just for some chords, and across two different systems of
vertical operations. -/
structure HorizontalSystem (S : DiskEnhancement.HorizontalSystem v) (X Y : VerticalEvaluation o)
    (k l : ℕ) where
  admissible {P : Topology.Prism} (f : HorizontalMap P k l) : Prop
  pairColor {P Q : Topology.Prism} {f : HorizontalMap P k l} (a : admissible f) (r : Q ⟶ P) :
    admissible (f.pull r)
  op {P : Topology.Prism} {f : HorizontalMap P k l} {p q : _}
    (a : admissible f) (e : S.Shifts f p q) (j : Fin l) :
      SupportedMap (X.tensorFamily p.face).diagram (Y.cat (q.face j))
  name {P : Topology.Prism} {f : HorizontalMap P k l} {p q : _}
    (a : admissible f) (e : S.Shifts f p q) (j : Fin l) (z : ∀ i, ObjectFamily (p.face i)) :
      (op a e j).evalLabels MarkedDG.objectLabels z = (S.horizontalTerm e j).evaluate z
  comm {P Q : Topology.Prism} {f : HorizontalMap P k l} {p q : _}
    (a : admissible f) (e : S.Shifts f p q) (j : Fin l) (r : Q ⟶ P) :
      (op a e j).CommSquare (op (pairColor a r) (e.pull r) j)
        (fun _ => X.pull _ r) (Y.pull _ r)

variable (H : InterchangeTest.HorizontalSystem S X Y k l)
variable {f : HorizontalMap P k l} {x : Layout P (k, m)} {y : Layout P (l, m)}
variable (g : H.admissible f) (e : v.Acts (DiskEnhancement.horizontal f m) x y)

/-- Sweep across each row. -/
def evalHorizontal (g : H.admissible f) (e : v.Acts (DiskEnhancement.horizontal f m) x y)
    (z : EvalBoundary X F x) :
    EvalBoundary Y F y :=
  fun j => (H.op g (S.shifts e j.2) j.1).evalLabels F (fun i => z (i, j.2))

lemma evalHorizontal_back (z : EvalBoundary X F x) (r : Q ⟶ P) :
    (evalHorizontal H g e z).back r =
      evalHorizontal H (H.pairColor g r) (e.pull r) (z.back r) :=
  funext fun j => (H.comm g (S.shifts e j.2) j.1 r).evalLabels F (fun i => z (i, j.2))

lemma evalHorizontal_names (z : EvalBoundary X MarkedDG.objectLabels x) :
    evalHorizontal H g e z =
      ((rectangularOperations v P).horizontalOps S).horizontalMap e (objectTest v P) z :=
  funext fun _ => H.name g _ _ _

/-- The desired equation. -/
def Fits (g : H.admissible f) (e : v.Acts (DiskEnhancement.horizontal f m) x y)
    (u : VerticalMap P m n) (z : EvalBoundary X F x) : Prop :=
  evalHorizontal (F := F) H g (S.trim_wide e u) (evalVertical (x := x) (F := F) B u z) =
    evalVertical (x := y) (F := F) D u (evalHorizontal H g e z)

def Compatible (u : VerticalMap P m n) : Prop :=
  ∀ ⦃f : HorizontalMap P k l⦄ ⦃x y⦄ (g : H.admissible f)
    (e : v.Acts (DiskEnhancement.horizontal f m) x y)
    ⦃F : LaxLabels.{1} MarkedDG⦄ (z : EvalBoundary X F x), Fits B D H g e u z

variable (u : VerticalMap P m n)

lemma fits_names (z : EvalBoundary X MarkedDG.objectLabels x) :
    Fits B D H g e u z := by
  unfold Fits
  rw [evalHorizontal_names H g e, evalHorizontal_names, evalVertical_names, evalVertical_names]
  exact (rectangularOperations v P).comparisonMap S e u (objectTest v P) z

section
-- Flatten each side of the interchange equation.
variable (j : Cell (l, n))

def top (g : H.admissible f) (e : v.Acts (DiskEnhancement.horizontal f m) x y)
    (u : VerticalMap P m n) (j : Cell (l, n)) :
    SupportedMap (X.tensorFamily x.edgeColor).diagram (Y.cat ((trim y u).edgeColor j)) :=
  Split.flatten (fun i => X.cat (x.edgeColor i)) Prod.mk
    (H.op g (S.shifts (S.trim_wide e u) j.2) j.1)
    (fun i => B.verticalMap (column x i) u j.2)
    (fun _ _ _ _ h => Prod.mk.inj h)

def side (g : H.admissible f) (e : v.Acts (DiskEnhancement.horizontal f m) x y)
    (u : VerticalMap P m n) (j : Cell (l, n)) :
    SupportedMap (X.tensorFamily x.edgeColor).diagram (Y.cat ((trim y u).edgeColor j)) :=
  Split.flatten (fun i => X.cat (x.edgeColor i)) (fun r i => (i, r))
    (D.verticalMap (column y j.1) u j.2)
    (fun r => H.op g (S.shifts e r) j.1)
    (fun _ _ _ _ h => (Prod.mk.inj h).symm)

lemma top_evalLabels (z : EvalBoundary X F x) :
    (top B H g e u j).evalLabels F z =
      evalHorizontal (F := F) H g (S.trim_wide e u) (evalVertical (x := x) (F := F) B u z) j := by
  rw [top, Split.eval]; rfl

lemma side_evalLabels (z : EvalBoundary X F x) :
    (side D H g e u j).evalLabels F z =
      evalVertical D u (evalHorizontal H g e z) j := by
  rw [side, Split.eval]; rfl

lemma match_evalLabels (z : EvalBoundary X MarkedDG.objectLabels x) :
    (top B H g e u j).evalLabels MarkedDG.objectLabels z =
      (side D H g e u j).evalLabels MarkedDG.objectLabels z := by
  rw [top_evalLabels, side_evalLabels]
  exact congrFun (fits_names B D H g e u z) j

end

namespace Compatible
variable {B D H u}

/-- Interchange after restriction implies interchange. -/
lemma reflect (r : Q ⟶ P) (h : Compatible B D H (u.pull r)) :
    Compatible B D H u := by
  intro f x y g e F z
  unfold Fits
  funext j
  rw [← top_evalLabels B H g e, ← side_evalLabels]
  suffices top B H g e u j = side D H g e u j from by rw [this]
  refine SupportedMap.qff_cancel (Y.cohomologyIdentification.dk_pull _ r).qff
    (fun _ => v.available _)
    (match_evalLabels B D H g e u j) ?_
  apply SupportedMap.ext_evalLabels
  intro F' z'
  rw [SupportedMap.post_evalLabels, SupportedMap.post_evalLabels, top_evalLabels, side_evalLabels]
  exact congrFun (show
    (evalHorizontal (F := F') H g (S.trim_wide e u) (evalVertical (x := x) B u (F := F') z')).back r =
      (evalVertical D u (evalHorizontal H g e (F := F') z')).back r by
        rw [evalHorizontal_back, evalVertical_back, evalVertical_back, evalHorizontal_back]
        exact h (H.pairColor g r) (e.pull r) _) j

/-- Descent to a vertex, by constant extension of test data. -/
lemma vertex (h : Compatible B D H u) (r : Topology.Prism.unit ⟶ P) :
    Compatible B D H (u.pull r) := by
  intro f x y g e F z
  let s := Topology.Prism.const P Topology.Prism.unit.point
  have rs : r ≫ s = 𝟙 Topology.Prism.unit := Topology.Prism.ext fun _ => Topology.Prism.unit_eq _ _
  have h' := congrArg (fun a => EvalBoundary.back (X := Y) a r)
    (h (H.pairColor g s) (e.pull s) (z.back s))
  rw [evalHorizontal_back, evalVertical_back, evalVertical_back, evalHorizontal_back,
      EvalBoundary.twice] at h'
  change Fits B D H (H.pairColor g (r ≫ s)) (e.pull _) (u.pull r) (z.back _) at h'
  rw [rs, EvalBoundary.id] at h'
  exact h'

lemma seq {t : ℕ} {w : VerticalMap P n t}
    (hu : Compatible B D H u) (hw : Compatible B D H w) :
    Compatible B D H (u.seq w) := by
  intro f x y g e F z
  unfold Fits
  rw [evalVertical_seq, evalVertical_seq]
  exact Eq.trans (hw g (S.trim_wide e u) _) (congrArg (evalVertical D w) (hu g e z))

lemma inert (i : u.Inert) : Compatible B D H u := by
  obtain ⟨d, rfl⟩ := i
  intro f x y g e F z
  unfold Fits
  funext j
  rw [evalVertical_slice, evalHorizontal]
  simp only [evalVertical_slice]
  rfl

lemma detect (h : ∀ j, Compatible B D H (u.seq (.one _ j))) :
    Compatible B D H u := by
  intro f x y g e F z
  unfold Fits
  funext ⟨i, j⟩
  have big := h j g e z
  unfold Fits at big
  rw [evalVertical_seq, evalVertical_seq] at big
  have small := congrFun (Eq.trans
    (Eq.symm (inert (B := B) (D := D) (u := .one _ j) ⟨_, rfl⟩ g (S.trim_wide e u)
      (evalVertical (x := x) B u z))) big) (i, 0)
  rw [evalVertical_one, evalVertical_one] at small
  exact small

/-- Nullary interchange follows already from names. -/
lemma empty (u : VerticalMap P 0 n) : Compatible B D H u := by
  intro f x y g e F z
  unfold Fits
  funext j
  rw [← top_evalLabels, ← side_evalLabels]
  let z' : EvalBoundary X MarkedDG.objectLabels x := fun i => i.2.elim0
  rw [show z = fun i => F.labelOfObj (z' i) from funext fun i => i.2.elim0]
  rw [SupportedMap.evalLabels_constObj, SupportedMap.evalLabels_constObj, match_evalLabels]

lemma path (st : ConnectedSubdivisions) (x y : HeightTuple Topology.Prism.unit m)
    (h : Compatible B D H x.verticalBar) : Compatible B D H y.verticalBar := by
  obtain ⟨Q, r, s, p, rfl, rfl⟩ := st x y
  exact vertex (reflect (u := p.verticalBar) r h) s

omit [IntervalOperations] in
lemma alone_inert : (OrderedTuple.verticalBar (M := CouponArray.Height P) (.alone 1)).Inert := by
  have : OrderedTuple.verticalBar (M := CouponArray.Height P) (.alone 1) = .id .. :=
    VerticalBar.ext (Incidence.ext
        (fun _ _ => iff_of_true trivial (Subsingleton.elim ..))
        (fun _ _ _ _ => rfl)) (by funext i; fin_cases i <;> rfl)
  rw [this]
  exact .id

/-- `GeneratedByBinary` induction, deformation, and base cases. -/
lemma all (sc : GeneratedByBinary) (st : ConnectedSubdivisions)
    (snap_ok : Compatible B D H (binaryContraction Topology.Prism.unit))
    (u : VerticalMap P m n) : Compatible B D H u := by
  refine sc P (fun _ _ => Compatible B D H)
    (fun _ => inert) ?_ (fun _ _ => seq) (fun _ => detect) _ _ u
  intro m s small
  let r := Topology.Prism.const Topology.Prism.unit P.point
  apply reflect r
  change Compatible _ _ _ (s.pull r).verticalBar
  interval_cases m
  · exact empty _
  · exact path st _ _ (inert alone_inert)
  · exact path st _ _ snap_ok

end Compatible

def horizontal (L : HorizontalAction S X) (k l : ℕ) :
    InterchangeTest.HorizontalSystem S X X k l where
  admissible _ := True
  pairColor _ _ := trivial
  op _ := L.rowOperation
  name _ e j := (L.realizes_rowOperation e j).onLabels
  comm _ e j r := L.compatibleMap_rowOperation r e j

lemma interchange (sc : GeneratedByBinary) (st : ConnectedSubdivisions) (L : HorizontalAction S X)
    (h : BinaryInterchange B L) : Interchange B L := by
  intro P k l m n f x y e u t z
  let H := InterchangeTest.horizontal L k l
  have start : Compatible B B H (binaryContraction Topology.Prism.unit) :=
    fun _ _ _ _ e _ z => h _ e _ z
  exact Compatible.all sc st start u (show H.admissible f from trivial) e z

variable (f : NaturalComparison X Y)
variable {p q : HorizontalRow P 1}

omit [IntervalOperations] in
lemma same {g : HorizontalMap P 1 1} (h : g = .id ..) (e : S.Shifts g p q) : p = q := by
  obtain rfl := h
  exact congrArg₂_step ((S.push_id _).symm.trans e.left)
    ((S.push_id _).symm.trans e.right)
where
  congrArg₂_step {p q : HorizontalRow P 1} (h : p.left = q.left) (k : p.right = q.right) :
      p = q := by
    cases p; cases q
    cases h; cases k; rfl

abbrev baseChangeMapOp (h : p = q) (j : Fin 1) :
    SupportedMap (X.tensorFamily p.face).diagram (Y.cat (q.face j)) := by
  subst q
  exact ((X.tensorFamily p.face).var j).post ((f.baseChangeMap P).app _)

def unarySystem (S : DiskEnhancement.HorizontalSystem v) :
    InterchangeTest.HorizontalSystem S X Y 1 1 where
  admissible g := g = .id ..
  pairColor eq _ := by cases eq; exact rfl
  op h e := baseChangeMapOp f (same h e)
  name := by
    rintro P _ p q rfl e j z
    cases same rfl e
    change (((X.tensorFamily p.face).var j).post ((f.baseChangeMap P).app _)).evalLabels _ _ = _
    have row : S.horizontalTerm e j = .var p.face j :=
      ((rectangularOperations v P).horizontalOps S).row_id p j
    rw [row, SupportedMap.post_evalLabels, SupportedMap.var_evalLabels, MarkedDG.objectLabels_map, (f.baseChangeMap P).obj]; rfl
  comm := by
    rintro P Q _ p q h e j r
    cases same h e
    change (((X.tensorFamily p.face).var j).post ((f.baseChangeMap P).app _)).CommSquare
      (((X.tensorFamily (p.pull r).face).var j).post ((f.baseChangeMap Q).app _)) _ _
    apply SupportedMap.CommSquare.of_evalLabels
    intro F z
    rw [SupportedMap.post_evalLabels, SupportedMap.var_evalLabels, SupportedMap.post_evalLabels,
        SupportedMap.var_evalLabels,
      ← F.map_comp, ← f.natural, F.map_comp]; rfl

lemma evalHorizontal_unarySystem (S : DiskEnhancement.HorizontalSystem v) (x : Layout P (1, m))
    (z : EvalBoundary X F x) :
    evalHorizontal (unarySystem f S) (f := .id ..) rfl (v.act_id x) z =
      fun i => F.map ((f.baseChangeMap P).app _) (z i) := by
  funext ⟨i, j⟩
  change (((X.tensorFamily (horizontalRow x j).face).var i).post _).evalLabels _ _ = _
  rw [SupportedMap.post_evalLabels, SupportedMap.var_evalLabels]; rfl

lemma initialIdentificationUnarySystem :
    Compatible B D (unarySystem f S) (binaryContraction P) := by
  intro g x y h e F z
  obtain rfl : g = .id .. := h
  obtain rfl : x = y := (v.act_id x).symm.trans e
  unfold Fits
  rw [evalHorizontal_unarySystem, evalHorizontal_unarySystem]
  funext ⟨i, j⟩
  fin_cases j
  unfold evalVertical
  erw [B.binaryContraction_evalLabels (column x i) F, D.binaryContraction_evalLabels (column x i) F]
  exact (f.baseChangeMap P).evalLabels ((column x i).feasible 0) ((column x i).feasible 1) F _ _

lemma compare (sc : GeneratedByBinary) (st : ConnectedSubdivisions) (P : Topology.Prism) :
    (compatibleMap (f.baseChangeMap P)).OnVerticalOps (B.ops P) (D.ops P) := by
  intro m n p u j
  change (B.verticalMap p u j).CommSquare (D.verticalMap p u j) _ _
  apply SupportedMap.CommSquare.of_evalLabels
  intro F z
  have h := Compatible.all sc st (initialIdentificationUnarySystem B D f) u
    (f := .id ..) rfl (v.act_id p.box) (F := F) (fun i => z i.2)
  unfold Fits at h
  rw [evalHorizontal_unarySystem, evalHorizontal_unarySystem] at h
  exact congrFun h (0, j)

end InterchangeTest

theorem interchangeCriterion [IntervalOperations] {v : ArrayAction} {S : HorizontalSystem v}
    {C : CylinderAlgebra .bare} {o : PrismExtension C}
    (sc : GeneratedByBinary) (st : ConnectedSubdivisions) :
    InterchangeCriterion S o where
  interchange B H := InterchangeTest.interchange B sc st H
  compatibleMap f B D := InterchangeTest.compare B D f sc st

end

end OAI.Geometry.Skein.DiskEnhancement
