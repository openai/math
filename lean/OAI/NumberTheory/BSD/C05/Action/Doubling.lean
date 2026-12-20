module

public import OAI.NumberTheory.BSD.C05.Grid.Rep.Basic
public import OAI.NumberTheory.BSD.C04.Wall.Marker
public import OAI.NumberTheory.BSD.C04.Herm.Pad

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05.Action.Doubling
open ShaFiniteness Stage

variable {M : MarkAlg} {b ι : Type}

abbrev Vtx (b ι : Type) := Herm ι ℚ × Herm b ℚ

@[ext]
structure Label (M : MarkAlg) (b ι : Type) [Finite b] where
  wall : WallPos ι ℚ
  mark : M.Lbl b

variable [Finite b]

namespace Label

instance : One (Label M b ι) := ⟨⟨0, 1⟩⟩
instance : Mul (Label M b ι) :=
  ⟨fun a c => ⟨a.wall + c.wall, a.mark * c.mark⟩⟩

instance : CommMonoid (Label M b ι) where
  one_mul _ := Label.ext (zero_add _) (one_mul _)
  mul_one _ := Label.ext (add_zero _) (mul_one _)
  mul_assoc _ _ _ := Label.ext (add_assoc ..) (mul_assoc ..)
  mul_comm _ _ := Label.ext (add_comm ..) (mul_comm ..)

def ofWall (p : WallPos ι ℚ) : Label M b ι := ⟨p, 1⟩
def ofMark (a : M.Lbl b) : Label M b ι := ⟨0, a⟩

variable (a c : Label M b ι)
@[simp] lemma wall_one : (1 : Label M b ι).wall = 0 := rfl
@[simp] lemma mark_one : (1 : Label M b ι).mark = 1 := rfl
@[simp] lemma wall_mul : (a * c).wall = a.wall + c.wall := rfl
@[simp] lemma mark_mul : (a * c).mark = a.mark * c.mark := rfl

inductive Pencil : Label M b ι → Label M b ι → Prop
  | wall {v w : Wall ι} (h : v.Alt w) {s t : Thick ℚ} (hs : 0 < s.val) (ht : 0 < t.val) :
    Pencil (ofWall (WallPos.single v s)) (ofWall (WallPos.single w t))
  | mark {a c : M.Lbl b} (h : a.Pencil c) : Pencil (ofMark a) (ofMark c)

/-- Increment on the width index. -/
def deg (i : b ↪ ι) (a : Label M b ι) : Herm ι ℚ :=
  a.wall.weight + a.mark.wt.pad i

variable (i : b ↪ ι)

@[simp] lemma deg_one : (1 : Label M b ι).deg i = 0 := by simp [deg]
@[simp] lemma deg_mul : (a * c).deg i = a.deg i + c.deg i := by
  simp only [deg, wall_mul, map_add, mark_mul, MarkAlg.Lbl.wt_mul, Herm.pad_add]
  exact add_add_add_comm ..

@[simp] lemma deg_ofWall (p : WallPos ι ℚ) :
    (ofWall (M := M) p).deg i = p.weight := by simp [deg, ofWall]

@[simp] lemma deg_ofMark (a : M.Lbl b) :
    (ofMark a).deg i = a.wt.pad i := by simp [deg, ofMark]

end Label

abbrev Drift (b : Type) := Herm b ℚ →+ Herm b ℚ

@[reducible] def shape (M : MarkAlg) (i : b ↪ ι) (d : Drift b) : Shape where
  Vtx := Vtx b ι
  Lbl := Label M b ι
  Has x a y := x.1 + a.deg i = y.1 ∧ x.2 + d a.mark.wt = y.2
  has_one x := by simp
  has_mul ha hc := by
    simp only [Label.deg_mul, ← add_assoc, ha.1, hc.1, Label.mark_mul,
      MarkAlg.Lbl.wt_mul, map_add, ha.2, hc.2, and_self]

abbrev Sheet (M : MarkAlg) (i : b ↪ ι) (d : Drift b) (C : Stage) :=
  Rep (shape M i d) C

variable {C : Stage} {i : b ↪ ι} {d : Drift b}

open Label

structure Reg (D : Sheet M i d C) (k : C.Scalars Kalg) : Prop where
  add {a c e : M.Lbl b} (h : a.AddRel c e) {x y}
      (ha : (shape M i d).Has x (ofMark a) y)
      (hc : (shape M i d).Has x (ofMark c) y)
      (he : (shape M i d).Has x (ofMark e) y) :
    D.map _ he = D.map _ ha + D.map _ hc
  scalar (r : Kalg) (x) (h : (shape M i d).Has x (ofMark (M.scalar b r)) x) :
    D.map _ h = k.map (D.obj x) r
  pencil {p q : Label M b ι} (h : p.Pencil q) {x y z w}
      (h₁ : (shape M i d).Has x p y)
      (h₂ : (shape M i d).Has x q z)
      (h₃ : (shape M i d).Has y q w)
      (h₄ : (shape M i d).Has z p w) :
    ((D.map _ h₁).prod (D.map _ h₂)).LExact
      (D.map _ h₃ ∘ₒ Obj.fst _ _ - D.map _ h₄ ∘ₒ Obj.snd _ _)

structure Clone [Finite ι] (D : Sheet M i d C) (k : C.Scalars Kalg) : Prop extends Reg D k where
  vol (x : Vtx b ι) : (D.obj x).vol = x.1.delta

/-! ## Reading off marker and wall actions after removing drift -/

abbrev slot (b : Type) (W : Herm ι ℚ) : Vtx b ι := (W, 0)

lemma has_slot (a : Label M b ι) {U V : Herm ι ℚ} (h : U + a.deg i = V) :
    (shape M i 0).Has (slot b U) a (slot b V) := ⟨h, zero_add 0⟩

lemma has_wall (p : WallPos ι ℚ) {U V : Herm ι ℚ} (h : U + p.weight = V) :
    (shape M i 0).Has (slot b U) (ofWall p) (slot b V) :=
  has_slot _ (by simpa)

lemma has_mark (a : M.Lbl b) {U V : Herm ι ℚ} (h : U + a.wt.pad i = V) :
    (shape M i 0).Has (slot b U) (ofMark a) (slot b V) :=
  has_slot _ (by simpa)

variable (D : Sheet M i 0 C)

abbrev spaces (W : Herm ι ℚ) := D.obj (slot b W)

def op (a : Label M b ι) : GOp (spaces D) (spaces D) :=
  GOp.create (a.deg i) fun _ _ h => D.map a (has_slot a h)

@[simp] lemma deg_op (a : Label M b ι) : (op D a).deg = a.deg i := rfl

lemma run_op (a : Label M b ι) {U V} (h : U + a.deg i = V) :
    (op D a).run U V = D.map a (has_slot a h) :=
  GOp.run_create _ _ h

lemma op_one : op D 1 = 1 := by
  refine GOp.ext_on (by simp) ?_
  intro U V h
  obtain rfl : U = V := by simpa using h
  rw [deg_op] at h
  rw [run_op D 1 h, D.map_one, GOp.run_one]

lemma op_mul (a c : Label M b ι) : op D (a * c) = op D a * op D c := by
  rw [mul_comm a]
  refine GOp.ext_on (by simp) ?_
  intro U V h
  have h₁ : U + c.deg i + a.deg i = V := by simpa [add_assoc] using h
  rw [deg_op] at h
  rw [run_op _ (c * a) h, GOp.run_mul_right _ _ rfl, deg_op,
    run_op _ c rfl, run_op _ a h₁]
  exact D.map_mul _ _

lemma op_commute (a c : Label M b ι) : Commute (op D a) (op D c) := by
  rw [Commute, SemiconjBy, ← op_mul, ← op_mul, mul_comm]

def wall : WallAct WallPos.weight (spaces D) where
  op p := op D (ofWall p)
  deg p := by simp
  zero := op_one D
  add p q := by
    rw [← op_mul]
    exact congrArg _ (Label.ext rfl (one_mul 1).symm)

lemma run_wall (p : WallPos ι ℚ) {U V} (h : U + p.weight = V) :
    (wall D p).run U V = D.map _ (has_wall p h) :=
  run_op _ (ofWall p) (by simpa)

variable {D} {k : C.Scalars Kalg}

namespace Reg

variable (hD : Reg D k)

/-- Marker action. -/
def act : MarkerAct M (Herm.padAdd i) (spaces D) where
  op a := op D (ofMark a)
  deg a := (deg_op D _).trans (deg_ofMark i a)
  one := op_one D
  mul a c := by
    rw [← op_mul]
    exact congrArg _ (Label.ext (zero_add 0).symm rfl)
  add {a c e} h U V := by
    by_cases hw : U + a.wt.pad i = V
    · rw [run_op _ _ (by simp [← h.2.1, hw]), run_op _ _ (by simpa),
        run_op _ _ (by simp [← h.1, hw])]
      exact hD.add h _ _ _
    · rw [GOp.off, GOp.off, GOp.off, add_zero] <;>
        simpa only [deg_op, deg_ofMark, ← h.1, ← h.2.1]

lemma run_act (a : M.Lbl b) {U V} (h : U + a.wt.pad i = V) :
    (hD.act a).run U V = D.map _ (has_mark a h) :=
  run_op _ (ofMark a) (by simpa)

lemma linear : hD.act.Linear k := by
  intro r W
  rw [hD.run_act _ (by simp)]
  exact hD.scalar _ _ _

lemma commutes : hD.act.Commutes (wall D) :=
  fun _ _ => op_commute ..

end Reg

end OAI.NumberTheory.BSD.C05.Action.Doubling
