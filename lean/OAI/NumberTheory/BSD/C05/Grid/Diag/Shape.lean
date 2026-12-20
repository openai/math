module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.Face
public import OAI.NumberTheory.BSD.C05.Grid.Pair.Pos
public import OAI.NumberTheory.BSD.C05.Grid.Rep.Basic
public import OAI.NumberTheory.BSD.C05.Mark.Alg
public import OAI.NumberTheory.BSD.C04.Wall.GOp
public import OAI.NumberTheory.BSD.Cat.Mat.Defs

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C05

/-! ## Labels -/

/-- Monomial of walls, times a homogeneous marker section. -/
@[ext] structure FLbl (M : MarkAlg) (ι : Bool → Type) [∀ b, Finite (ι b)] where
  walls : DWallPos ι
  mark : M.Lbl (ι true)

variable {M : MarkAlg} {ι : Bool → Type} [∀ b, Finite (ι b)]

namespace FLbl

instance : One (FLbl M ι) := ⟨⟨0,1⟩⟩
instance : Mul (FLbl M ι) := ⟨fun a b => ⟨a.walls + b.walls, a.mark * b.mark⟩⟩

instance : CommMonoid (FLbl M ι) where
  one_mul a := FLbl.ext (zero_add a.walls) (one_mul a.mark)
  mul_one a := FLbl.ext (add_zero a.walls) (mul_one a.mark)
  mul_assoc a b c := FLbl.ext (add_assoc a.walls b.walls c.walls) (mul_assoc a.mark b.mark c.mark)
  mul_comm a b := FLbl.ext (add_comm a.walls b.walls) (mul_comm a.mark b.mark)

instance : Inhabited (FLbl M ι) := ⟨1⟩

variable (a b : FLbl M ι)

@[simp] theorem walls_one : (1 : FLbl M ι).walls = 0 := rfl
@[simp] theorem mark_one : (1 : FLbl M ι).mark = 1 := rfl
@[simp] theorem walls_mul : (a*b).walls = a.walls + b.walls := rfl
@[simp] theorem mark_mul : (a*b).mark = a.mark * b.mark := rfl

def ofWalls (p : DWallPos ι) : FLbl M ι := ⟨p, 1⟩
def ofMark (x : M.Lbl (ι true)) : FLbl M ι := ⟨0, x⟩

/-- Single wall of the indicated thickness (1 if thickness is
nonpositive). -/
def wall (w : DWall ι) (t : ℝ) : FLbl M ι := ofWalls (w.single t)

/-- Scalar label. -/
def scalar (r : Kalg) : FLbl M ι := ofMark (M.scalar (ι true) r)

variable (p q : DWallPos ι) (x y : M.Lbl (ι true))

@[simp] theorem walls_ofWalls : (ofWalls p : FLbl M ι).walls = p := rfl
@[simp] theorem mark_ofWalls : (ofWalls p : FLbl M ι).mark = 1 := rfl
@[simp] theorem walls_ofMark : (ofMark x : FLbl M ι).walls = 0 := rfl
@[simp] theorem mark_ofMark : (ofMark x : FLbl M ι).mark = x := rfl

@[simp] theorem ofWalls_zero : ofWalls 0 = (1 : FLbl M ι) := rfl
@[simp] theorem ofMark_one : ofMark 1 = (1 : FLbl M ι) := rfl

theorem ofWalls_add : ofWalls (p + q) = (ofWalls p : FLbl M ι) * ofWalls q :=
  FLbl.ext rfl (one_mul (1 : M.Lbl (ι true))).symm

theorem ofMark_mul : ofMark (x * y) = (ofMark x : FLbl M ι) * ofMark y :=
  FLbl.ext (add_zero (0 : DWallPos ι)).symm rfl

theorem ofWalls_mul_ofMark : ofWalls a.walls * ofMark a.mark = a :=
  FLbl.ext (add_zero a.walls) (one_mul a.mark)

@[simp] theorem walls_wall (w : DWall ι) (t : ℝ) :
    (wall w t : FLbl M ι).walls = w.single t := rfl

@[simp] theorem mark_wall (w : DWall ι) (t : ℝ) :
    (wall w t : FLbl M ι).mark = 1 := rfl

@[simp] theorem walls_scalar (r : Kalg) :
    (scalar r : FLbl M ι).walls = 0 := rfl

@[simp] theorem mark_scalar (r : Kalg) :
    (scalar r : FLbl M ι).mark = M.scalar (ι true) r := rfl

/-- Width increment on applying this label. -/
def deg (a : FLbl M ι) : DWidth ι :=
  a.walls.weight + DWidth.single true (a.mark.wt.cast ℝ)

private theorem cast_zero (α : Type) : (0 : Herm α ℚ).cast ℝ = 0 := by
  ext i j
  simp [Herm.cast_apply]

private theorem cast_add {α : Type} (A B : Herm α ℚ) :
    (A + B).cast ℝ = A.cast ℝ + B.cast ℝ := by
  ext i j
  simp [Herm.cast_apply]

@[simp] theorem deg_ofWalls : (ofWalls p : FLbl M ι).deg = p.weight := by
  rw [deg, walls_ofWalls, mark_ofWalls, MarkAlg.Lbl.wt_one, cast_zero,
    DWidth.single_zero, add_zero]

theorem deg_ofMark :
    (ofMark x : FLbl M ι).deg = DWidth.single true (x.wt.cast ℝ) := by
  simp [deg]

@[simp] theorem deg_one : (1 : FLbl M ι).deg = 0 := by
  rw [← ofWalls_zero, deg_ofWalls]
  simp

@[simp] theorem deg_scalar (r : Kalg) : (scalar r : FLbl M ι).deg = 0 := by
  rw [scalar, deg_ofMark, MarkAlg.Lbl.wt_scalar, cast_zero, DWidth.single_zero]

@[simp] theorem deg_mul : (a*b).deg = a.deg + b.deg := by
  unfold deg
  rw [walls_mul, mark_mul, MarkAlg.Lbl.wt_mul, cast_add, DWidth.single_add,
    DWallPos.weight_add]
  exact add_add_add_comm ..

theorem deg_wall (w : DWall ι) {t} (ht : 0 ≤ t) :
    (wall w t : FLbl M ι).deg = t • w.cost := by
  rw [wall, deg_ofWalls]
  exact w.weight_single ht

theorem wall_add (w : DWall ι) {t u} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    wall w (t+u) = (wall w t : FLbl M ι) * wall w u := by
  unfold wall
  rw [w.single_add ht hu, ofWalls_add]

@[simp] theorem wall_zero (w : DWall ι) : wall w 0 = (1 : FLbl M ι) := by
  simp [wall]

/-- Pairs of labels on which the pencil sequence must be left exact.
We use alternate walls with arbitrary positive thicknesses, and
basepoint-free marker pencils of rank-one weight. -/
inductive Pencil : FLbl M ι → FLbl M ι → Prop
  | wall {w w' : DWall ι} {t t' : ℝ} (h : w.Alt w')
      (ht : 0 < t) (ht' : 0 < t') :
      Pencil (wall w t) (wall w' t')
  | mark {x y : M.Lbl (ι true)} (h : x.Pencil y) :
      Pencil (ofMark x) (ofMark y)

end FLbl

/-! ## Shape and reindexing -/

/-- Vertex: allowed face together with width. -/
@[ext] structure FVtx (ι : Bool → Type) (ok : DFace ι → Prop) where
  face : {f // ok f}
  width : DWidth ι

variable {ok : DFace ι → Prop}

/-- Diagram shape at fixed axes. -/
abbrev FShape (M : MarkAlg) (ι : Bool → Type) [∀ b, Finite (ι b)]
    (ok : DFace ι → Prop) : Shape where
  Vtx := FVtx ι ok
  Lbl := FLbl M ι
  Has x a y := x.face ≤ y.face ∧ x.width + a.deg = y.width
  has_one _ := ⟨le_rfl, by simp⟩
  has_mul hx hy := ⟨hx.1.trans hy.1, by rw [FLbl.deg_mul, ← add_assoc, hx.2, hy.2]⟩

namespace FShape
variable (M)

@[implicit_reducible] def shift (ok : DFace ι → Prop) (T : DWidth ι) :
    (FShape M ι ok).Hom (FShape M ι ok) where
  vtx x := ⟨x.face, x.width + T⟩
  lbl := .id _
  has {i j a} h := ⟨h.1, show i.width + T + a.deg = j.width + T by
    rw [add_right_comm, h.2]⟩

@[implicit_reducible] def incl {ok' : DFace ι → Prop} (h : ∀ f, ok f → ok' f) :
    (FShape M ι ok).Hom (FShape M ι ok') where
  vtx x := ⟨⟨x.face.1, h _ x.face.2⟩, x.width⟩
  lbl := .id _
  has k := ⟨k.1, k.2⟩

end FShape

/-! ## Diagrams -/

/-- Diagram of face-width objects. -/
abbrev Diagram (M : MarkAlg) (ι : Bool → Type) [∀ b, Finite (ι b)]
    (ok : DFace ι → Prop) (C : Stage) := Rep (FShape M ι ok) C

/-- Diagram on all faces. -/
abbrev FDiag (M : MarkAlg) (ι : Bool → Type) [∀ b, Finite (ι b)]
    (C : Stage) := Diagram M ι (fun _ => True) C

/-- Diagram on grid shape (points and curves). -/
abbrev GDiag (M : MarkAlg) (ι : Bool → Type) [∀ b, Finite (ι b)]
    (C : Stage) := Diagram M ι DFace.Tiny C

/-- Diagram on the empty face only. -/
abbrev EDiag (M : MarkAlg) (ι : Bool → Type) [∀ b, Finite (ι b)]
    (C : Stage) := Diagram M ι (fun f => f = ⊥) C

namespace Rep

variable {C : Stage} (d : Diagram M ι ok C)

/-- Object at an allowed face, as a function of width. -/
@[implicit_reducible] def cell (f : {f // ok f}) (W : DWidth ι) : C.Obj :=
  d.obj ⟨f, W⟩

/-- Face restriction at fixed width. -/
def res {f g : {f // ok f}} (h : f ≤ g) (W : DWidth ι) :
    d.cell f W ⟶ₒ d.cell g W :=
  d.map (i := ⟨f,W⟩) (j := ⟨g,W⟩) 1 ⟨h, by simp⟩

/-- Label action at fixed face (width-changing map). -/
def op (f : {f // ok f}) (a : FLbl M ι) :
    GOp (d.cell f) (d.cell f) :=
  GOp.create a.deg fun U V h =>
    d.map (i := ⟨f,U⟩) (j := ⟨f,V⟩) a ⟨le_rfl, h⟩

@[simp] theorem deg_op (f : {f // ok f}) (a : FLbl M ι) :
    (d.op f a).deg = a.deg := rfl

theorem op_run (f : {f // ok f}) (a : FLbl M ι) {U V : DWidth ι} (h : U + a.deg = V) :
    (d.op f a).run U V =
      d.map (i := ⟨f,U⟩) (j := ⟨f,V⟩) a ⟨le_rfl, h⟩ :=
  GOp.run_create _ _ h

/-- Translate widths by a fixed width. -/
@[implicit_reducible] def shift (T : DWidth ι) : Diagram M ι ok C :=
  d.pre (FShape.shift M ok T)

/-- Restrict to some allowed faces. -/
@[implicit_reducible] def restrictFaces {sub : DFace ι → Prop}
    (h : ∀ f, sub f → ok f) : Diagram M ι sub C :=
  d.pre (FShape.incl M h)

@[implicit_reducible] def tiny (d : FDiag M ι C) : GDiag M ι C :=
  d.restrictFaces (fun _ _ => trivial)

@[implicit_reducible] def bare (d : FDiag M ι C) : EDiag M ι C :=
  d.restrictFaces (fun _ _ => trivial)


/-- General shape API: given two shape morphisms agreeing on labels and
one uniform label from one to the other, get a diagram map. -/
def preMap {P : Shape} {Q : Shape} (D : Rep Q C) (p q : P.Hom Q)
    (hl : p.lbl = q.lbl) (a : Q.Lbl)
    (h : ∀ i, Q.Has (p.vtx i) a (q.vtx i)) :
    D.pre p ⟶ᵣ D.pre q where
  app i := D.map a (h i)
  naturality {i j} b k := calc
    _ = D.map (p.lbl b * a) (Q.has_mul (p.has k) (h j)) :=
      (D.map_mul (p.has k) (h j)).symm
    _ = D.map (a * q.lbl b) (Q.has_mul (h i) (q.has k)) :=
      D.map_eq (by rw [hl, mul_comm])
    _ = _ := D.map_mul (h i) (q.has k)

/-- Label action as morphism between shifts. -/
def shiftMap (a : FLbl M ι) {T U : DWidth ι} (h : T + a.deg = U) :
    d.shift T ⟶ᵣ d.shift U :=
  d.preMap (FShape.shift M ok T) (FShape.shift M ok U) rfl a fun i =>
    ⟨le_rfl, show i.width + T + a.deg = i.width + U by rw [add_assoc, h]⟩

def selfShiftMap (a : FLbl M ι) : d ⟶ᵣ d.shift a.deg :=
  d.preMap (Shape.id _) (FShape.shift M ok a.deg) rfl a fun _ => ⟨le_rfl, rfl⟩

end Rep
end OAI.NumberTheory.BSD.C05

namespace OAI.NumberTheory.BSD.C05

variable {M : MarkAlg} {ι : Bool → Type} [∀ b, Finite (ι b)]


namespace Rep

variable {C : Stage} {ok : DFace ι → Prop} (d : Diagram M ι ok C)

/-- Diagram axioms of equational type. -/
structure Rels (k : C.Scalars Kalg) : Prop where
  /-- Marker additivity, written for arbitrary widths
  (off the weight equality both sides are automatically zero). -/
  add (f) {a b c : M.Lbl (ι true)} (h : a.AddRel b c) (U V) :
    (d.op f (.ofMark a)).run U V + (d.op f (.ofMark b)).run U V =
    (d.op f (.ofMark c)).run U V
  /-- Scalar labels act by scalars. -/
  scalar (f) (r : Kalg) (U) :
    (d.op f (.scalar r)).run U U = k.map (d.cell f U) r
  /-- Listed wall acts by zero, also if taken thicker. -/
  zero (f : {f // ok f}) (w : DWall ι) {t : ℝ} (ht : 0 < f.val.thick w)
      (h : f.val.thick w ≤ t) (U V) :
    (d.op f (.wall w t)).run U V = 0

/-- Pencil sequence `(a,b)`, `(-b,a)` exact through middle. -/
def Pencils : Prop :=
  ∀ (f) {a b : FLbl M ι}, a.Pencil b → (d.op f a).Lex (d.op f b)

/-- Cutting sequence (multiply by wall, restrict) exact through middle. -/
def Cutting : Prop :=
  ∀ (f g : {f // ok f}) {w t} (h : f.val.Cuts g.val w t) {U V}
    (_ : U + t • w.cost = V),
    ((d.op f (.wall w t)).run U V).LExact (d.res (f := f) (g := g) h.le V)

/-- Diagram rules. -/
structure Reg (k : C.Scalars Kalg) : Prop where
  rels : d.Rels k
  pencil : d.Pencils
  cut : d.Cutting

/-- Diagram rules and length formula. -/
structure Grid (k : C.Scalars Kalg) (m : ℝ) : Prop extends Reg d k where
  nonneg : 0 ≤ m
  vol (f) (W) : (d.cell f W).vol = m * f.val.cap W

end Rep
end OAI.NumberTheory.BSD.C05
