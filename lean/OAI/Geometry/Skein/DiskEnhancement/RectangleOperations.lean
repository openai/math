import OAI.Geometry.Skein.DiskEnhancement.OperationSyntax

/-!
A rectangle can be read by columns or by rows. Interchange identifies the two evaluations.
-/

/-! ## Reading rectangles in their two directions -/

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open CouponArray SpatialAlgebra

variable {P Q : Topology.Prism} {k l h m n o : ℕ} {a b c : ArrayIdx}

abbrev HorizontalMap (P : Topology.Prism) := HorizontalBar (Disk P)

abbrev VerticalMap (P : Topology.Prism) := VerticalBar (CouponArray.Height P)

abbrev BoundaryTuple (P : Topology.Prism) (k : ℕ) := DiskEnhancement.BoundaryFamily (Fin k) P

def horizontal (f : HorizontalMap P k l) (n : ℕ) : BarFamily P (k, n) (l, n) :=
  ⟨f, .id ..⟩

def vertical (k : ℕ) (u : VerticalMap P m n) : BarFamily P (k, m) (k, n) :=
  ⟨.id .., u⟩

lemma wide_seq (f : HorizontalMap P k l) (g : HorizontalMap P l h) (n : ℕ) :
    (horizontal f n).seq (horizontal g n) = horizontal (f.seq g) n :=
  Bar.ext rfl (VerticalBar.id_seq _)

lemma vertical_seq (k : ℕ) (u : VerticalMap P m n) (w : VerticalMap P n o) :
    (vertical k u).seq (vertical k w) = vertical k (u.seq w) :=
  Bar.ext (HorizontalBar.id_seq _) rfl

lemma vertical_horizontal (f : HorizontalMap P k l) (u : VerticalMap P m n) :
    (vertical k u).seq (horizontal f n) = ⟨f, u⟩ :=
  Bar.ext (HorizontalBar.id_seq f) (VerticalBar.seq_id u)

lemma horizontal_vertical (f : HorizontalMap P k l) (u : VerticalMap P m n) :
    (horizontal f m).seq (vertical l u) = ⟨f, u⟩ :=
  Bar.ext (HorizontalBar.seq_id f) (VerticalBar.id_seq u)

lemma crossed (f : HorizontalMap P k l) (u : VerticalMap P m n) :
    (vertical k u).seq (horizontal f n) = (horizontal f m).seq (vertical l u) :=
  (vertical_horizontal ..).trans (horizontal_vertical ..).symm

structure VerticalColumn (P : Topology.Prism) (n : ℕ) where
  pt : Vertex n → VertexLabel P
  feasible (j : Fin n) : Feasible (pt j.castSucc) (pt j.succ)

structure HorizontalRow (P : Topology.Prism) (k : ℕ) where
  left : BoundaryTuple P k
  right : BoundaryTuple P k
  slits : FeasibleFamily left right

def HorizontalRow.pull (p : HorizontalRow P k) (r : Q ⟶ P) : HorizontalRow Q k :=
  ⟨p.left.pull r, p.right.pull r, p.slits.pull r⟩

abbrev HorizontalRow.face (p : HorizontalRow P k) : Fin k → EdgeColor P :=
  p.slits.colors

def HorizontalRow.box (p : HorizontalRow P k) : Layout P (k, 1) where
  frame i j := (stackedOutput (p.slits i)).frame 0 j
  feasible := by rintro ⟨i,j⟩; fin_cases j; exact p.slits i
  pp _ := LabelPair.pp _

lemma feasible_refl [IntervalOperations] (x : VertexLabel P) : Feasible x x :=
  fun p => ⟨DiskEnhancement.idle (x.conf p)⟩

namespace VerticalColumn

abbrev face (s : VerticalColumn P n) (j : Fin n) : EdgeColor P :=
  familyColor (s.feasible j)

def pull (s : VerticalColumn P n) (r : Q ⟶ P) : VerticalColumn Q n :=
  ⟨fun i => (s.pt i).pull r, fun j => feasible_pull (s.feasible j) r⟩

def box (s : VerticalColumn P n) : Layout P (1, n) where
  frame _ := s.pt
  feasible i := s.feasible i.2
  pp _ := LabelPair.pp _

lemma ext {s s' : VerticalColumn P n} (h : s.pt = s'.pt) : s = s' := by
  cases s; cases s'; cases h; rfl

variable [IntervalOperations]

lemma span (s : VerticalColumn P n) {i j : Vertex n} (h : i ≤ j) :
    Feasible (s.pt i) (s.pt j) := by
  induction j using Fin.induction with
  | zero =>
    rw [le_antisymm h (Fin.zero_le _)]
    exact feasible_refl _
  | succ j ih =>
    rcases h.eq_or_lt with e | e
    · rw [e]; exact feasible_refl _
    · exact feasible_comp (ih (Nat.le_of_lt_succ e)) (s.feasible j)

def cut (s : VerticalColumn P m) (u : VerticalMap P m n) : VerticalColumn P n where
  pt j := s.pt (u.vertex j)
  feasible _ := s.span (u.mono (Nat.le_succ _))

end VerticalColumn

def column (x : Layout P a) (i : Fin a.1) : VerticalColumn P a.2 :=
  ⟨x.frame i, fun j => x.feasible (i, j)⟩

def boundaryFamily (x : Layout P a) (j : Vertex a.2) : BoundaryTuple P a.1 :=
  fun i => x.frame i j

def horizontalRow (x : Layout P a) (j : Fin a.2) : HorizontalRow P a.1 :=
  ⟨boundaryFamily x j.castSucc, boundaryFamily x j.succ, fun i => x.feasible (i, j)⟩

def trim [IntervalOperations] (x : Layout P a) (u : VerticalMap P a.2 n) :
    Layout P (a.1, n) where
  frame i := ((column x i).cut u).pt
  feasible i := ((column x i.1).cut u).feasible i.2
  pp _ := LabelPair.pp _

structure HorizontalSystem (v : ArrayAction) where
  push {P k l : _} (f : HorizontalMap P k l) (x : BoundaryTuple P k) : BoundaryTuple P l
  pick {P k l : _} (e : Fin l ↪ Fin k) (x : BoundaryTuple P k) :
    push (.pick _ e) x = fun j => x (e j)
  seq {P k l h : _} (f : HorizontalMap P k l) (g : HorizontalMap P l h) (x : BoundaryTuple P k) :
    push (f.seq g) x = push g (push f x)
  pull {P Q k l : _} (f : HorizontalMap P k l) (x : BoundaryTuple P k) (r : Q ⟶ P) :
    push (f.pull r) (x.pull r) = (push f x).pull r
  boundaryFamily_play {P a b : _} (f : BarFamily P a b) (x : Layout P a) (j : Vertex b.2) :
    boundaryFamily (v.act f x) j = push f.horizontal (boundaryFamily x (f.vertical.vertex j))

variable {v : ArrayAction}

namespace HorizontalSystem

variable (S : HorizontalSystem v)

lemma acts {f : BarFamily P a b} {x y} :
    v.Acts f x y ↔ ∀ j, S.push f.horizontal (boundaryFamily x (f.vertical.vertex j)) =
      boundaryFamily y j := by
  constructor
  · rintro rfl j
    exact (S.boundaryFamily_play ..).symm
  · intro h
    exact Layout.ext (funext fun i => funext fun j =>
      congrFun ((S.boundaryFamily_play ..).trans (h j)) i)

lemma push_id (x : BoundaryTuple P k) : S.push (.id ..) x = x :=
  S.pick (.refl _) x

structure Shifts (f : HorizontalMap P k l) (p : HorizontalRow P k) (q : HorizontalRow P l) :
    Prop where
  left : S.push f p.left = q.left
  right : S.push f p.right = q.right

lemma shift_id (p : HorizontalRow P k) : S.Shifts (.id ..) p p :=
  ⟨S.push_id _, S.push_id _⟩

variable {S}
variable {f : HorizontalMap P k l} {g : HorizontalMap P l h} {p : HorizontalRow P k}
  {q : HorizontalRow P l}

lemma Shifts.seq (e : S.Shifts f p q) {r : HorizontalRow P h} (d : S.Shifts g q r) :
    S.Shifts (f.seq g) p r :=
  ⟨by rw [S.seq, e.left, d.left], by rw [S.seq, e.right, d.right]⟩

lemma Shifts.pull (e : S.Shifts f p q) (r : Q ⟶ P) :
    S.Shifts (f.pull r) (p.pull r) (q.pull r) :=
  ⟨(S.pull f p.left r).trans (congrArg (·.pull r) e.left),
    (S.pull f p.right r).trans (congrArg (·.pull r) e.right)⟩

lemma Shifts.box (e : S.Shifts f p q) :
    v.Acts (horizontal f 1) p.box q.box := by
  apply S.acts.mpr
  intro j; fin_cases j
  · exact e.left
  · exact e.right

variable (S)

lemma shifts {x y}
    (e : v.Acts (horizontal f n) x y) (j : Fin n) :
    S.Shifts f (horizontalRow x j) (horizontalRow y j) :=
  ⟨S.acts.mp e j.castSucc, S.acts.mp e j.succ⟩

lemma moves_feasibleFamily {x y : BoundaryTuple P k} (f : HorizontalMap P k l)
    (p : FeasibleFamily x y) :
    FeasibleFamily (S.push f x) (S.push f y) := by
  let z : HorizontalRow P k := ⟨x, y, p⟩
  let w := horizontalRow (v.act (horizontal f 1) z.box) 0
  have h : S.Shifts f z w := S.shifts (f := f) (x := z.box) rfl 0
  change FeasibleFamily (S.push f z.left) (S.push f z.right)
  rw [h.left, h.right]
  exact w.slits

include S

lemma play_column (x : Layout P a) (i : Fin a.1) :
    v.Acts (horizontal (.one _ i) a.2) x (column x i).box := by
  apply S.acts.mpr; intro j
  rw [horizontal, HorizontalBar.one]
  exact S.pick _ (boundaryFamily x j)

lemma play_horizontalRow (x : Layout P a) (j : Fin a.2) :
    v.Acts (vertical a.1 (.one _ j)) x (horizontalRow x j).box := by
  apply S.acts.mpr; intro i
  fin_cases i
  · exact S.push_id (boundaryFamily x j.castSucc)
  · exact S.push_id (boundaryFamily x j.succ)

variable [IntervalOperations]

lemma play_trim (x : Layout P a) (u : VerticalMap P a.2 n) :
    v.Acts (vertical a.1 u) x (trim x u) :=
  S.acts.mpr fun _ => S.push_id _

lemma play_cut (x : VerticalColumn P m) (u : VerticalMap P m n) :
    v.Acts (vertical 1 u) x.box (x.cut u).box :=
  S.play_trim x.box u

lemma trim_wide {x y} (e : v.Acts (horizontal f m) x y) (u : VerticalMap P m n) :
    v.Acts (horizontal f n) (trim x u) (trim y u) :=
  S.acts.mpr fun j => S.acts.mp e (u.vertex j)

lemma separate {f : BarFamily P a b} {x y} (e : v.Acts f x y) :
    v.Acts (horizontal f.horizontal b.2) (trim x f.vertical) y :=
  by have h := S.acts.mp e; exact S.acts.mpr h

end HorizontalSystem

/-- Bar operations. -/
structure RectangleOperations (v : ArrayAction) (D : OperationSyntax P) where
  rectangle {a b : ArrayIdx} {f : BarFamily P a b} {x y : _} (e : v.Acts f x y) (j : Cell b) :
    D.expr x.edgeColor (y.edgeColor j)
  atSet {a b : ArrayIdx} {f : BarFamily P a b} {x y : _} (e : v.Acts f x y) (j : Cell b) :
    D.atSet (rectangle e j) = {i | f.hit i j}
  inert {a b : ArrayIdx} {f : BarFamily P a b} {x y : _} (e : v.Acts f x y)
    (hf : f.Inert) {i j : _} (h : f.hit i j) (t : x.edgeColor i = y.edgeColor j) :
    rectangle e j = D.select _ i t
  seq {a b c : ArrayIdx} {f : BarFamily P a b} {g : BarFamily P b c} {x y z : _}
    (e : v.Acts f x y) (e' : v.Acts g y z) (j : Cell c)
    (d : D.DisjointInputs (rectangle e)) :
    rectangle (e.seq e') j = D.sub (rectangle e' j) (rectangle e) d

structure HorizontalOperations (S : HorizontalSystem v) (D : OperationSyntax P) where
  row {k l : ℕ} {f : HorizontalMap P k l} {p q : _} (e : S.Shifts f p q) (j : Fin l) :
    D.expr p.face (q.face j)
  atSet {k l : ℕ} {f : HorizontalMap P k l} {p q : _} (e : S.Shifts f p q) (j : Fin l) :
    D.atSet (row e j) = {i | f.hit i j}
  inert {k l : ℕ} {f : HorizontalMap P k l} {p q : _} (e : S.Shifts f p q)
    (hf : f.Inert) {i j : _} (h : f.hit i j) (t : p.face i = q.face j) :
    row e j = D.select _ i t
  seq {k l h : ℕ} {f : HorizontalMap P k l} {g : HorizontalMap P l h} {p q r : _}
    (e : S.Shifts f p q) (e' : S.Shifts g q r) (j : Fin h)
    (d : D.DisjointInputs (row e)) :
    row (e.seq e') j = D.sub (row e' j) (row e) d

/-- Vertical operations. -/
structure VerticalOperations [IntervalOperations] (D : OperationSyntax P) where
  col {m n : ℕ} (s : VerticalColumn P m) (u : VerticalMap P m n) (j : Fin n) :
    D.expr s.face ((s.cut u).face j)
  atSet {m n : ℕ} (s : VerticalColumn P m) (u : VerticalMap P m n) (j : Fin n) :
    D.atSet (col s u j) = {i | u.hit i j}
  inert {m n : ℕ} (s : VerticalColumn P m) (u : VerticalMap P m n)
    (hu : u.Inert) {i j : _} (h : u.hit i j) (t : s.face i = (s.cut u).face j) :
    col s u j = D.select _ i t
  seq {m n o : ℕ} (s : VerticalColumn P m) (u : VerticalMap P m n) (w : VerticalMap P n o) (j : Fin o)
    (d : D.DisjointInputs (col s u)) :
    col s (u.seq w) j = D.sub (col (s.cut u) w j) (col s u) d

variable {D : OperationSyntax P}

abbrev InputValues (D : OperationSyntax P) (t : D.test) (x : Layout P a) :=
  ∀ i, D.val t (x.edgeColor i)

namespace RectangleOperations

variable (A : RectangleOperations v D)
variable {f : BarFamily P a b} {g : BarFamily P b c} {x : Layout P a} {y : Layout P b}
  {z : Layout P c}

lemma disjointInputs (e : v.Acts f x y) : D.DisjointInputs (A.rectangle e) := by
  intro i j k
  rw [A.atSet, A.atSet]
  exact fun p q => f.right p q

abbrev evalRectangle (e : v.Acts f x y) (t : D.test) (s : InputValues D t x) :
    InputValues D t y :=
  fun j => D.read t (A.rectangle e j) s

lemma evalRectangle_seq (e : v.Acts f x y) (d : v.Acts g y z) {w : BarFamily P a c}
    (h : f.seq g = w) (k : v.Acts w x z) (t : D.test) (s : InputValues D t x) :
    A.evalRectangle k t s = A.evalRectangle d t (A.evalRectangle e t s) := by
  subst w
  funext j
  change D.read t (A.rectangle (e.seq d) j) s = _
  rw [A.seq e d j (A.disjointInputs e), D.read_sub]

lemma evalRectangle_square {r : ArrayIdx} {f' : BarFamily P a r} {g' : BarFamily P r c}
    {y' : Layout P r} (e : v.Acts f x y) (d : v.Acts g y z)
    (e' : v.Acts f' x y') (d' : v.Acts g' y' z)
    (h : f.seq g = f'.seq g') (t : D.test) (s : InputValues D t x) :
    A.evalRectangle d t (A.evalRectangle e t s) = A.evalRectangle d' t (A.evalRectangle e' t s) :=
  (A.evalRectangle_seq e d h (e'.seq d') t s).symm.trans
    (A.evalRectangle_seq e' d' rfl (e'.seq d') t s)

variable (S : HorizontalSystem v)

lemma evalRectangle_column (t : D.test) (s : InputValues D t x) (i : Fin a.1)
    (j : Fin a.2) :
    A.evalRectangle (S.play_column x i) t s (0, j) = s (i, j) := by
  unfold evalRectangle
  rw [A.inert (j := (0, j)) (S.play_column x i) ⟨⟨_, rfl⟩, .id⟩ (i := (i, j)) ⟨rfl, rfl⟩ rfl,
      D.read_select]

lemma evalRectangle_horizontalRow (t : D.test) (s : InputValues D t x) (j : Fin a.2)
    (i : Fin a.1) :
    A.evalRectangle (S.play_horizontalRow x j) t s (i, 0) = s (i, j) := by
  unfold evalRectangle
  rw [A.inert (j := (i, 0)) (S.play_horizontalRow x j) ⟨.id, ⟨_, rfl⟩⟩ (i := (i, j)) ⟨rfl, rfl⟩ rfl,
      D.read_select]

section Across
variable {f : HorizontalMap P k l} {p : HorizontalRow P k} {q : HorizontalRow P l}

lemma eye (p : HorizontalRow P k) (i : Cell (k, 1)) : p.face i.1 = p.box.edgeColor i := by
  obtain ⟨i, j⟩ := i; fin_cases j; rfl

variable {S}

def row (e : S.Shifts f p q) (j : Fin l) : D.expr p.face (q.face j) :=
  D.sub (A.rectangle e.box (j, 0))
    (fun i => D.select p.face i.1 (eye p i))
    (D.disjointInputs_pre _ _ (fun _ _ h => Prod.ext h (@Subsingleton.elim (Fin 1) _ _ _)) _)

lemma atSet_row (e : S.Shifts f p q) (j : Fin l) :
    D.atSet (A.row e j) = {i | f.hit i j} := by
  simp_rw [row, D.atSet_sub, A.atSet, D.atSet_select]
  ext i; constructor
  · rintro ⟨⟨_, _⟩, ⟨p, _⟩, rfl⟩
    exact p
  · exact fun h => ⟨(i, 0), ⟨h, rfl⟩, rfl⟩

abbrev columnValues (p : HorizontalRow P k) (t : D.test) := ∀ i, D.val t (p.face i)

def table {p : HorizontalRow P k} {t : D.test} (s : columnValues p t) : InputValues D t p.box :=
  fun i => eye p i ▸ s i.1

lemma read_row (e : S.Shifts f p q) (j : Fin l) (t : D.test) (s : columnValues p t) :
    D.read t (A.row e j) s = A.evalRectangle e.box t (table s) (j, 0) := by
  rw [row, D.read_sub]
  simp_rw [D.read_select]
  rfl

lemma evalRectangle_row (e : S.Shifts f p q) (j : Fin l) (t : D.test) (s : InputValues D t p.box) :
    A.evalRectangle e.box t s (j, 0) = D.read t (A.row e j) (fun i => s (i, 0)) := by
  rw [A.read_row]
  apply congrArg (fun z => A.evalRectangle e.box t z (j, 0))
  funext ⟨_, i⟩; fin_cases i; rfl

variable (S)

def horizontalOps : HorizontalOperations S D where
  row := A.row
  atSet := A.atSet_row
  inert e hf i j h t := by
    apply D.detect
    intro T s
    rw [A.read_row, D.read_select, evalRectangle,
      A.inert (j := (j, 0)) e.box ⟨hf, .id⟩ (i := (i, 0)) ⟨h, rfl⟩ t, D.read_select]
    rfl
  seq e e' j _ := by
    apply D.detect
    intro T s
    rw [A.read_row, A.evalRectangle_seq e.box e'.box (wide_seq ..), A.evalRectangle_row e',
        D.read_sub]
    simp_rw [A.read_row]

lemma evalRectangle_wide {x y} (e : v.Acts (horizontal f n) x y) (t : D.test)
    (s : InputValues D t x)
    (j : Fin l) (r : Fin n) :
    A.evalRectangle e t s (j, r) =
      D.read t ((A.horizontalOps S).row (S.shifts e r) j) (fun i => s (i, r)) := by
  refine (A.evalRectangle_horizontalRow S t (A.evalRectangle e t s) r j).symm.trans ?_
  rw [A.evalRectangle_square e (S.play_horizontalRow y r) (S.play_horizontalRow x r)
      (S.shifts e r).box (crossed _ _).symm, A.evalRectangle_row (S.shifts e r)]
  exact congrArg (D.read t (A.row (S.shifts e r) j))
    (funext (A.evalRectangle_horizontalRow S t s r))

end Across

variable [IntervalOperations]

omit [IntervalOperations] in
lemma col_disjointInputs (p : VerticalColumn P m) :
    D.DisjointInputs (fun i : Cell (1, m) => D.var p.face i.2) := by
  intro i j k
  rw [D.atSet_var, D.atSet_var]
  simp only [Set.mem_singleton_iff]
  exact fun h l => Prod.ext (@Subsingleton.elim (Fin 1) _ _ _) (h.symm.trans l)

def col (p : VerticalColumn P m) (u : VerticalMap P m n) (j : Fin n) :
    D.expr p.face ((p.cut u).face j) :=
  D.sub (A.rectangle (S.play_cut p u) (0, j)) (fun i => D.var p.face i.2)
    (col_disjointInputs p)

lemma atSet_col (p : VerticalColumn P m) (u : VerticalMap P m n) (j : Fin n) :
    D.atSet (A.col S p u j) = {i | u.hit i j} := by
  simp_rw [col, D.atSet_sub, A.atSet, D.atSet_var]
  ext i; constructor
  · rintro ⟨⟨_, _⟩, ⟨_, h⟩, rfl⟩
    exact h
  · exact fun h => ⟨(0, i), ⟨rfl, h⟩, rfl⟩

lemma read_col (p : VerticalColumn P m) (u : VerticalMap P m n) (j : Fin n)
    (t : D.test) (s : ∀ i, D.val t (p.face i)) :
    D.read t (A.col S p u j) s =
      A.evalRectangle (S.play_cut p u) t (fun i => s i.2) (0, j) := by
  rw [col, D.read_sub]
  exact congrArg _ (funext fun _ => D.read_var ..)

lemma evalRectangle_col (p : VerticalColumn P m) (u : VerticalMap P m n) (j : Fin n)
    (t : D.test) (s : InputValues D t p.box) :
    A.evalRectangle (S.play_cut p u) t s (0, j) =
      D.read t (A.col S p u j) (fun i => s (0, i)) := by
  rw [A.read_col]
  apply congrArg (fun z => A.evalRectangle (S.play_cut p u) t z (0, j))
  funext ⟨i, _⟩; fin_cases i; rfl

def verticalOps : VerticalOperations D where
  col := A.col S
  atSet := A.atSet_col S
  inert p u hu i j h t := by
    apply D.detect
    intro T s
    rw [A.read_col, D.read_select, evalRectangle,
      A.inert (S.play_cut p u) ⟨.id, hu⟩ (i := (0, i)) (j := (0, j))
        ⟨rfl, h⟩ t, D.read_select]
  seq p u w j _ := by
    apply D.detect
    intro T s
    rw [A.read_col, A.evalRectangle_seq (S.play_cut p u) (S.play_cut (p.cut u) w)
      (vertical_seq ..), A.evalRectangle_col, D.read_sub]
    exact congrArg _ (funext fun i => (A.read_col S p u i T s).symm)

lemma evalRectangle_trim (x : Layout P a) (u : VerticalMap P a.2 n)
    (t : D.test) (s : InputValues D t x) (i : Fin a.1) (j : Fin n) :
    A.evalRectangle (S.play_trim x u) t s (i, j) =
      D.read t ((A.verticalOps S).col (column x i) u j) (fun r => s (i, r)) := by
  refine (A.evalRectangle_column S t (A.evalRectangle (S.play_trim x u) t s) i j).symm.trans ?_
  rw [A.evalRectangle_square _ _ (S.play_column x i) (S.play_cut (column x i) u)
      (crossed (.one _ i) u), A.evalRectangle_col S]
  exact congrArg (D.read t (A.col S (column x i) u j))
    (funext (A.evalRectangle_column S t s i))

end RectangleOperations

namespace HorizontalOperations

variable {S : HorizontalSystem v} (H : HorizontalOperations S D)
variable {f : HorizontalMap P k l} {g : HorizontalMap P l h}

lemma disjointInputs {p q} (e : S.Shifts f p q) : D.DisjointInputs (H.row e) := by
  intro i j k'
  rw [H.atSet, H.atSet]
  exact fun r t => f.right_unique r t

def horizontalMap {x y} (e : v.Acts (horizontal f n) x y) (t : D.test) (s : InputValues D t x) :
    InputValues D t y :=
  fun j => D.read t (H.row (S.shifts e j.2) j.1) (fun i => s (i, j.2))

lemma horizontalMap_seq {x y z} (e : v.Acts (horizontal f n) x y)
    (d : v.Acts (horizontal g n) y z)
    (b : v.Acts (horizontal (f.seq g) n) x z)
    (t : D.test) (s : InputValues D t x) :
    H.horizontalMap b t s = H.horizontalMap d t (H.horizontalMap e t s) := by
  funext j
  unfold horizontalMap
  rw [H.seq (S.shifts e j.2) (S.shifts d j.2) j.1 (H.disjointInputs _), D.read_sub]

lemma row_id (p : HorizontalRow P k) (j : Fin k) :
    H.row (S.shift_id p) j = D.var _ j :=
  H.inert _ .id (i := j) (j := j) rfl rfl

lemma horizontalMap_id (x : Layout P a) (t : D.test) (s : InputValues D t x) :
    H.horizontalMap (f := .id ..) (v.act_id x) t s = s := by
  funext j; rw [horizontalMap, H.row_id, D.read_var]

end HorizontalOperations

variable [IntervalOperations]
namespace VerticalOperations

variable (B : VerticalOperations D)

lemma disjointInputs (s : VerticalColumn P m) (u : VerticalMap P m n) :
    D.DisjointInputs (B.col s u) := by
  intro i j k
  rw [B.atSet, B.atSet]
  exact fun r t => u.right_unique r t

def evalVertical (x : Layout P a) (u : VerticalMap P a.2 n) (t : D.test) (s : InputValues D t x) :
    InputValues D t (trim x u) :=
  fun j => D.read t (B.col (column x j.1) u j.2) (fun i => s (j.1, i))

lemma evalVertical_seq (x : Layout P a) (u : VerticalMap P a.2 n) (w : VerticalMap P n o)
    (t : D.test) (s : InputValues D t x) :
    B.evalVertical x (u.seq w) t s = B.evalVertical (trim x u) w t (B.evalVertical x u t s) := by
  funext j
  unfold evalVertical
  rw [B.seq _ u w j.2 (B.disjointInputs _ _), D.read_sub]
  rfl

lemma col_id (x : VerticalColumn P m) (j : Fin m) :
    B.col x (.id ..) j = D.var _ j :=
  B.inert x _ .id (i := j) (j := j) rfl rfl

lemma evalVertical_id (x : Layout P a) (t : D.test) (s : InputValues D t x) :
    B.evalVertical x (.id ..) t s = s := by
  funext j
  rw [evalVertical, B.col_id, D.read_var]

end VerticalOperations

variable {S : HorizontalSystem v}

/-- Interchange required of the two directions. -/
def InterchangeAt (B : VerticalOperations D) (H : HorizontalOperations S D) : Prop :=
  ∀ ⦃k l m n : ℕ⦄ ⦃f : HorizontalMap P k l⦄ ⦃x y⦄
    (e : v.Acts (horizontal f m) x y)
    (u : VerticalMap P m n) (t : D.test) (s : InputValues D t x),
    H.horizontalMap (S.trim_wide e u) t (B.evalVertical x u t s) =
      B.evalVertical y u t (H.horizontalMap e t s)

namespace RectangleOperations
variable (A : RectangleOperations v D) (S : HorizontalSystem v)

omit [IntervalOperations] in
lemma horizontalMap_evalRectangle {f : HorizontalMap P k l} {x y} (e : v.Acts (horizontal f m) x y)
    (t : D.test) (s : InputValues D t x) :
    (A.horizontalOps S).horizontalMap e t s = A.evalRectangle e t s :=
  (funext fun _ => A.evalRectangle_wide S e t s _ _).symm

lemma liftReparametrization_evalRectangle (x : Layout P a) (u : VerticalMap P a.2 n) (t : D.test)
    (s : InputValues D t x) :
    (A.verticalOps S).evalVertical x u t s = A.evalRectangle (S.play_trim x u) t s :=
  (funext fun _ => A.evalRectangle_trim S x u t s _ _).symm

lemma comparisonMap : InterchangeAt (A.verticalOps S) (A.horizontalOps S) := by
  intro k l m n f x y e u t s
  rw [horizontalMap_evalRectangle, horizontalMap_evalRectangle, liftReparametrization_evalRectangle,
      liftReparametrization_evalRectangle]
  exact A.evalRectangle_square _ _ _ _ (crossed f u) t s

end RectangleOperations

namespace InterchangeAt

variable (B : VerticalOperations D) (H : HorizontalOperations S D)

omit [IntervalOperations] in
lemma entries_disjointInputs (x : Layout P a) (i : Fin a.1) :
    D.DisjointInputs (fun r => D.var x.edgeColor (i, r)) := by
  intro r r' j
  rw [D.atSet_var, D.atSet_var]
  simp only [Set.mem_singleton_iff]
  exact fun p q => congrArg Prod.snd (p.symm.trans q)

def entries (x : Layout P a) (u : VerticalMap P a.2 n) (j : Fin n) (i : Fin a.1) :
    D.expr x.edgeColor ((trim x u).edgeColor (i, j)) :=
  D.sub (B.col (column x i) u j) (fun r => D.var x.edgeColor (i, r)) (entries_disjointInputs x i)

lemma atSet_entries (x : Layout P a) (u : VerticalMap P a.2 n) (j : Fin n) (i : Fin a.1) :
    D.atSet (entries B x u j i) = {r | r.1 = i ∧ u.hit r.2 j} := by
  simp_rw [entries, D.atSet_sub, D.atSet_var, B.atSet]
  ext ⟨r, s⟩
  simp; exact and_comm

lemma disjointInputs_entries (x : Layout P a) (u : VerticalMap P a.2 n) (j : Fin n) :
    D.DisjointInputs (entries B x u j) := by
  intro i i' r
  rw [atSet_entries, atSet_entries]
  exact fun p q => p.left.symm.trans q.left

variable {f : BarFamily P a b} {x : Layout P a} {y : Layout P b}

/-- The vertical/horizontal formula. -/
def piece (e : v.Acts f x y) (j : Cell b) :
    D.expr x.edgeColor (y.edgeColor j) :=
  D.sub (H.row (S.shifts (S.separate e) j.2) j.1)
    (entries B x f.vertical j.2) (disjointInputs_entries ..)

lemma read_piece (e : v.Acts f x y) (j : Cell b)
    (t : D.test) (s : InputValues D t x) :
    D.read t (piece B H e j) s =
      H.horizontalMap (S.separate e) t (B.evalVertical x f.vertical t s) j := by
  rw [piece, D.read_sub]
  apply congrArg
  funext i
  rw [entries, D.read_sub]
  exact congrArg _ (funext fun r => D.read_var ..)

omit [IntervalOperations] in
private lemma twice (t : D.test) {x y z : EdgeColor P} (xy : x = y) (yz : y = z)
    (a : D.val t x) :
    (yz ▸ (xy ▸ a : D.val t y) : D.val t z) = (xy.trans yz) ▸ a := by
  cases xy; cases yz; rfl

variable {B H}

def rectangleOperations (d : InterchangeAt B H) : RectangleOperations v D where
  rectangle := piece B H
  atSet e j := by
    simp_rw [piece, D.atSet_sub, H.atSet, atSet_entries]
    ext
    simp [Bar.hit]
  inert := by
    intro a b f x y e hf i j h p
    have r := (v.inert (S.play_trim x f.vertical) i (i.1, j.2) ⟨.id, hf.2⟩ ⟨rfl, h.2⟩).choose
    have t := r.symm.trans p
    apply D.detect
    intro T s
    rw [read_piece, D.read_select, HorizontalOperations.horizontalMap,
      H.inert (S.shifts (S.separate e) j.2) hf.1 h.1 t, D.read_select, VerticalOperations.evalVertical,
      B.inert (column x i.1) f.vertical hf.2 h.2 r, D.read_select]
    exact twice T r t (s i)
  seq := by
    intro a b c f g x y z e e' j _
    apply D.detect
    intro t s
    rw [D.read_sub, read_piece]
    have k : (fun i => D.read t (piece B H e i) s) =
        H.horizontalMap (S.separate e) t (B.evalVertical x f.vertical t s) :=
      funext fun i => read_piece ..
    rw [k, read_piece, H.horizontalMap_seq (S.trim_wide (S.separate e) g.vertical)
      (S.separate e') (S.separate (e.seq e'))]
    change H.horizontalMap _ t (H.horizontalMap _ t (B.evalVertical x (f.vertical.seq g.vertical) t
          s)) j = _
    rw [B.evalVertical_seq, d (S.separate e) g.vertical t]

lemma piece_rectangleOperations (A : RectangleOperations v D) (e : v.Acts f x y) (j : Cell b)
    (S : HorizontalSystem v) :
    piece (A.verticalOps S) (A.horizontalOps S) e j = A.rectangle e j := by
  apply D.detect
  intro t s
  rw [read_piece, A.horizontalMap_evalRectangle, A.liftReparametrization_evalRectangle]
  exact congrFun (A.evalRectangle_seq (S.play_trim x f.vertical) (S.separate e)
    (vertical_horizontal _ _) e t s).symm j

variable (d : InterchangeAt B H)

lemma see_wide {f : HorizontalMap P k l} {x y} (e : v.Acts (horizontal f m) x y)
    (t : D.test) (s : InputValues D t x) :
    d.rectangleOperations.evalRectangle e t s = H.horizontalMap e t s := by
  funext j
  refine (read_piece _ _ e j _ _).trans ?_
  change H.horizontalMap e t (B.evalVertical x (.id ..) t s) j = _
  rw [B.evalVertical_id]

lemma evalRectangle_vertical (x : Layout P a) (u : VerticalMap P a.2 n) (t : D.test)
    (s : InputValues D t x) :
    d.rectangleOperations.evalRectangle (S.play_trim x u) t s = B.evalVertical x u t s := by
  funext j
  exact (read_piece B H (S.play_trim x u) j t s).trans
    (congrFun (H.horizontalMap_id (trim x u) t (B.evalVertical x u t s)) j)

lemma row {f : HorizontalMap P k l} {p q} (e : S.Shifts f p q) (j : Fin l) :
    (d.rectangleOperations.horizontalOps S).row e j = H.row e j := by
  apply D.detect
  intro t s
  refine (d.rectangleOperations.read_row e j t s).trans ?_
  rw [see_wide]
  rfl

lemma col (p : VerticalColumn P m) (u : VerticalMap P m n) (j : Fin n) :
    (d.rectangleOperations.verticalOps S).col p u j = B.col p u j := by
  apply D.detect
  intro t s
  exact (d.rectangleOperations.read_col S p u j t s).trans
    (congrFun (d.evalRectangle_vertical p.box u t (fun i => s i.2)) (0, j))

end InterchangeAt

namespace OperationSyntax.PullbackMap

variable {D' : OperationSyntax Q} {r : Q ⟶ P} (L : D.PullbackMap D' r)

def OnFeasibleFamily (H : HorizontalOperations S D) (H' : HorizontalOperations S D') : Prop :=
  ∀ ⦃k l : ℕ⦄ ⦃f : HorizontalMap P k l⦄ ⦃p q⦄ (e : S.Shifts f p q) (j : Fin l),
    L.relates (H.row e j) (H'.row (e.pull r) j)

def OnVerticalOps (B : VerticalOperations D) (B' : VerticalOperations D') : Prop :=
  ∀ ⦃m n : ℕ⦄ (p : VerticalColumn P m) (u : VerticalMap P m n) (j : Fin n),
    L.relates (B.col p u j) (B'.col (p.pull r) (u.pull r) j)

def OnRectangleOperations (A : RectangleOperations v D) (A' : RectangleOperations v D') : Prop :=
  ∀ ⦃a b : ArrayIdx⦄ ⦃f : BarFamily P a b⦄ ⦃x y⦄ (e : v.Acts f x y) (j : Cell b),
    L.relates (A.rectangle e j) (A'.rectangle (e.pull r) j)

variable {L} {A : RectangleOperations v D} {A' : RectangleOperations v D'}

omit [IntervalOperations] in
lemma OnRectangleOperations.feasibleFamily (h : L.OnRectangleOperations A A')
    (S : HorizontalSystem v) :
    L.OnFeasibleFamily (A.horizontalOps S) (A'.horizontalOps S) := by
  intro k l f p q e j
  apply L.sub
  · exact h e.box (j, 0)
  · exact fun i => L.select _ (RectangleOperations.eye p i)

lemma OnRectangleOperations.verticalOps (h : L.OnRectangleOperations A A')
    (S : HorizontalSystem v) :
    L.OnVerticalOps (A.verticalOps S) (A'.verticalOps S) := by
  intro m n p u j
  apply L.sub
  · exact h (S.play_cut p u) (0, j)
  · exact fun _ => L.var _ _

lemma onRectangleOperations_of (S : HorizontalSystem v)
    (row : L.OnFeasibleFamily (A.horizontalOps S) (A'.horizontalOps S))
    (col : L.OnVerticalOps (A.verticalOps S) (A'.verticalOps S)) :
    L.OnRectangleOperations A A' := by
  intro a b f x y e j
  rw [← InterchangeAt.piece_rectangleOperations A e j S, ← InterchangeAt.piece_rectangleOperations
      A' _ j S]
  apply L.sub
  · exact row (S.shifts (S.separate e) j.2) j.1
  · intro i
    apply L.sub
    · exact col (column x i) f.vertical j.2
    · exact fun _ => L.var _ _

end OperationSyntax.PullbackMap

end

end OAI.Geometry.Skein.DiskEnhancement
