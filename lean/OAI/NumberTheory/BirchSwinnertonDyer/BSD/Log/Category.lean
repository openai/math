module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Ideal
public import Mathlib.CategoryTheory.Preadditive.Basic

/-! The category of controlled projectives. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log

/- Auxiliary switch to use actual matrices as morphisms in the exact case. -/

universe u v w

def StrictQuot (strict : Bool) {α : Type u} (r : Setoid α) : Type u :=
  cond strict α (Quotient r)

namespace StrictQuot

variable {α : Type u} {r : Setoid α} {s : Bool}

def mk : α → StrictQuot s r := by
  cases s
  · exact Quotient.mk _
  · exact id

theorem exact {a b : α} (h : (mk a : StrictQuot s r) = mk b) : r.r a b := by
  cases s
  · exact Quotient.exact h
  · rw [show a = b from h]

theorem sound (H : s = true → ∀ a b, r.r a b → a = b) {a b : α} (h : r.r a b) :
    (mk a : StrictQuot s r) = mk b := by
  cases s
  · exact Quotient.sound h
  · exact H rfl _ _ h

def lift {β : Sort v} (f : α → β) (h : ∀ a b, r.r a b → f a = f b) :
    StrictQuot s r → β := by
  cases s
  · exact Quotient.lift f h
  · exact f

theorem lift_mk {β : Sort v} (f : α → β) (h : ∀ a b, r.r a b → f a = f b) (a : α) :
    lift f h (mk a : StrictQuot s r) = f a := by cases s <;> rfl

def rep : StrictQuot s r → α := by
  cases s
  · exact Quotient.out
  · exact id

theorem mk_rep (x : StrictQuot s r) : mk (rep x) = x := by
  cases s
  · exact Quotient.out_eq _
  · rfl

end StrictQuot

variable {I : Type u} {R : I → Type v} [∀ i, Ring (R i)]

namespace Proj
open Control

variable {C : Control R}

/-- A raw representative of an arrow. -/
@[ext]
structure Rep (X Y : Proj C) where
  mat : MF R Y.n X.n
  good : C.Good mat
  right : C.Rel (mat*X.e) mat
  left : C.Rel (Y.e*mat) mat

def Rep.setoid (X Y : Proj C) : Setoid (Rep X Y) :=
  { r := fun a b => C.Rel a.mat b.mat
    iseqv := ⟨fun a => .refl a.good, Rel.symm, Rel.trans⟩ }

def Hom (X Y : Proj C) := StrictQuot C.strict (Rep.setoid X Y)

instance : Quiver (Proj C) := ⟨Hom⟩

variable {X Y Z W : Proj C}

/-- Arrow of a representative. -/
def Rep.arrow (a : Rep X Y) : X ⟶ Y := StrictQuot.mk a

@[simp]
theorem Rep.arrow_eq_iff (a b : Rep X Y) : a.arrow = b.arrow ↔ C.Rel a.mat b.mat := by
  constructor
  · exact StrictQuot.exact
  · refine StrictQuot.sound (r := Rep.setoid X Y) (s := C.strict) ?_ (a := a) (b := b)
    intro hs a' b' hab
    have : Exact C := ⟨C.zero_of_strict hs⟩
    exact Rep.ext (Rel.eq hab)

namespace Hom

/-- Raw constructor. -/
abbrev mk (a : MF R Y.n X.n) (good : C.Good a)
    (right : C.Rel (a*X.e) a) (left : C.Rel (Y.e*a) a) : X ⟶ Y :=
  Rep.arrow ⟨a,good,right,left⟩

/-- Some representative (canonical if the control is exact). -/
def rep (f : X ⟶ Y) : Rep X Y := StrictQuot.rep f

@[simp]
theorem arrow_rep (f : X ⟶ Y) : f.rep.arrow = f := StrictQuot.mk_rep f

@[elab_as_elim]
theorem induction {P : (X ⟶ Y) → Prop} (f : X ⟶ Y)
    (h : ∀ a : Rep X Y, P a.arrow) : P f :=
  f.arrow_rep ▸ h f.rep

/-- Underlying matrix of the chosen representative. -/
def mat (f : X ⟶ Y) := f.rep.mat
theorem good (f : X ⟶ Y) : C.Good f.mat := f.rep.good
theorem right (f : X ⟶ Y) : C.Rel (f.mat*X.e) f.mat := f.rep.right
theorem left (f : X ⟶ Y) : C.Rel (Y.e*f.mat) f.mat := f.rep.left

theorem eq_iff (f g : X ⟶ Y) : f = g ↔ C.Rel f.mat g.mat := by
  simpa only [arrow_rep, mat] using Rep.arrow_eq_iff f.rep g.rep

@[ext] theorem ext {f g : X ⟶ Y} (h : f.mat = g.mat) : f = g :=
  (eq_iff ..).mpr (.of_eq Y.size X.size h)

def lift {T : Sort w} (f : Rep X Y → T)
    (h : ∀ a b, C.Rel a.mat b.mat → f a = f b) :
    (X ⟶ Y) → T := StrictQuot.lift f h

@[simp] theorem lift_arrow {T : Sort w} (f : Rep X Y → T)
    (h : ∀ a b, C.Rel a.mat b.mat → f a = f b) (a : Rep X Y) :
    lift f h a.arrow = f a :=
  StrictQuot.lift_mk ..

section
universe u' v'
variable {J : Type u'} {S : J → Type v'} [∀ j, Ring (S j)]
  {D : Control S} {U V : Proj D}

def lift₂ {T : Sort w} (f : Rep X Y → Rep U V → T)
    (hl : ∀ a b a', C.Rel a.mat a'.mat → f a b = f a' b)
    (hr : ∀ a b b', D.Rel b.mat b'.mat → f a b = f a b') :
    (X ⟶ Y) → (U ⟶ V) → T :=
  lift (fun a => lift (f a) (hr a)) (by
    intro a a' ha
    funext g
    induction g using induction with
    | _ b =>
      rw [lift_arrow, lift_arrow]
      exact hl a b a' ha)

@[simp] theorem lift₂_arrow {T : Sort w} (f : Rep X Y → Rep U V → T)
    (hl : ∀ a b a', C.Rel a.mat a'.mat → f a b = f a' b)
    (hr : ∀ a b b', D.Rel b.mat b'.mat → f a b = f a b')
    (a : Rep X Y) (b : Rep U V) :
    lift₂ f hl hr a.arrow b.arrow = f a b := by simp [lift₂]

end
end Hom

namespace Rep

theorem rel_mat_arrow (a : Rep X Y) : C.Rel a.arrow.mat a.mat :=
  (arrow_eq_iff a.arrow.rep a).mp (Hom.arrow_rep _)

@[simp] theorem mat_arrow [Exact C] (a : Rep X Y) : a.arrow.mat = a.mat :=
  a.rel_mat_arrow.eq

@[simp] theorem rep_arrow [Exact C] (a : Rep X Y) : a.arrow.rep = a :=
  Rep.ext a.mat_arrow

def id (X : Proj C) : Rep X X := ⟨X.e, X.good, X.idem', X.idem'⟩

def comp (a : Rep X Y) (b : Rep Y Z) : Rep X Z where
  mat := b.mat * a.mat
  good := b.good.mul a.good
  right := by rw [MF.mul_assoc]; exact a.right.mul_left b.good
  left := by rw [← MF.mul_assoc]; exact b.left.mul_right a.good

@[simp] theorem id_mat (X : Proj C) : (id X).mat = X.e := rfl
@[simp] theorem comp_mat (a : Rep X Y) (b : Rep Y Z) : (a.comp b).mat = b.mat * a.mat := rfl

end Rep

instance : CategoryStruct (Proj C) where
  id X := (Rep.id X).arrow
  comp := Hom.lift₂ (fun a b => (a.comp b).arrow)
    (fun _ b _ h => (Rep.arrow_eq_iff ..).mpr (h.mul_left b.good))
    (fun a _ _ h => (Rep.arrow_eq_iff ..).mpr (h.mul_right a.good))

theorem id_eq (X : Proj C) : 𝟙 X = (Rep.id X).arrow := rfl

@[simp] theorem Rep.arrow_comp_arrow (a : Rep X Y) (b : Rep Y Z) :
    a.arrow ≫ b.arrow = (a.comp b).arrow := Hom.lift₂_arrow ..

instance : Category (Proj C) where
  id_comp f := by
    induction f using Hom.induction with
    | _ a =>
      rw [id_eq, Rep.arrow_comp_arrow]
      exact (Rep.arrow_eq_iff ..).mpr a.right
  comp_id f := by
    induction f using Hom.induction with
    | _ a =>
      rw [id_eq, Rep.arrow_comp_arrow]
      exact (Rep.arrow_eq_iff ..).mpr a.left
  assoc f g h := by
    induction f using Hom.induction
    induction g using Hom.induction
    induction h using Hom.induction
    simp only [Rep.arrow_comp_arrow]
    exact congrArg Rep.arrow (Rep.ext (MF.mul_assoc ..).symm)

namespace Rep

instance : Zero (Rep X Y) :=
  ⟨⟨0, C.good_zero Y.size X.size,
    .of_eq Y.size X.size (MF.zero_mul ..), .of_eq Y.size X.size (MF.mul_zero ..)⟩⟩

instance : Add (Rep X Y) :=
  ⟨fun a b => ⟨a.mat+b.mat, a.good.add b.good,
    by rw [MF.add_mul]; exact a.right.add b.right,
    by rw [MF.mul_add]; exact a.left.add b.left⟩⟩

instance : Neg (Rep X Y) :=
  ⟨fun a => ⟨-a.mat, a.good.neg,
    by rw [MF.neg_mul]; exact a.right.neg,
    by rw [MF.mul_neg]; exact a.left.neg⟩⟩

instance : Sub (Rep X Y) :=
  ⟨fun a b => ⟨a.mat-b.mat, a.good.sub b.good,
    by rw [MF.sub_mul]; exact a.right.sub b.right,
    by rw [MF.mul_sub]; exact a.left.sub b.left⟩⟩

@[simp] theorem zero_mat : (0 : Rep X Y).mat = 0 := rfl
@[simp] theorem add_mat (a b : Rep X Y) : (a+b).mat = a.mat+b.mat := rfl
@[simp] theorem neg_mat (a : Rep X Y) : (-a).mat = -a.mat := rfl
@[simp] theorem sub_mat (a b : Rep X Y) : (a-b).mat = a.mat-b.mat := rfl

end Rep

section Add
local instance : Zero (X ⟶ Y) := ⟨Rep.arrow 0⟩

local instance : Add (X ⟶ Y) := ⟨Hom.lift₂ (fun a b => (a+b).arrow)
  (fun _ b _ h => (Rep.arrow_eq_iff ..).mpr (h.add (.refl b.good)))
  (fun a _ _ h => (Rep.arrow_eq_iff ..).mpr ((Rel.refl a.good).add h))⟩

local instance : Neg (X ⟶ Y) := ⟨Hom.lift (fun a => (-a).arrow)
  (fun _ _ h => (Rep.arrow_eq_iff ..).mpr h.neg)⟩

local instance : Sub (X ⟶ Y) := ⟨Hom.lift₂ (fun a b => (a-b).arrow)
  (fun _ b _ h => (Rep.arrow_eq_iff ..).mpr (h.sub (.refl b.good)))
  (fun a _ _ h => (Rep.arrow_eq_iff ..).mpr ((Rel.refl a.good).sub h))⟩

theorem zero_eq : (0 : X ⟶ Y) = Rep.arrow 0 := rfl
@[simp] theorem Rep.arrow_add_arrow (a b : Rep X Y) :
    a.arrow + b.arrow = (a+b).arrow := Hom.lift₂_arrow ..
@[simp] theorem Rep.neg_arrow (a : Rep X Y) :
    -a.arrow = (-a).arrow := Hom.lift_arrow ..
@[simp] theorem Rep.arrow_sub_arrow (a b : Rep X Y) :
    a.arrow - b.arrow = (a-b).arrow := Hom.lift₂_arrow ..

local instance : AddCommGroup (X ⟶ Y) where
  add_assoc f g h := by
    induction f using Hom.induction
    induction g using Hom.induction
    induction h using Hom.induction
    simp only [Rep.arrow_add_arrow]
    exact congrArg Rep.arrow (Rep.ext (add_assoc ..))
  add_zero f := by
    induction f using Hom.induction
    rw [zero_eq, Rep.arrow_add_arrow]
    exact congrArg Rep.arrow (Rep.ext (add_zero _))
  zero_add f := by
    induction f using Hom.induction
    rw [zero_eq, Rep.arrow_add_arrow]
    exact congrArg Rep.arrow (Rep.ext (zero_add _))
  neg_add_cancel f := by
    induction f using Hom.induction
    rw [zero_eq, Rep.neg_arrow, Rep.arrow_add_arrow]
    exact congrArg Rep.arrow (Rep.ext (neg_add_cancel _))
  sub_eq_add_neg f g := by
    induction f using Hom.induction
    induction g using Hom.induction
    rw [Rep.neg_arrow, Rep.arrow_add_arrow, Rep.arrow_sub_arrow]
    exact congrArg Rep.arrow (Rep.ext (sub_eq_add_neg ..))
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm f g := by
    induction f using Hom.induction
    induction g using Hom.induction
    simp only [Rep.arrow_add_arrow]
    exact congrArg Rep.arrow (Rep.ext (add_comm ..))

instance : Preadditive (Proj C) where
  add_comp _ _ _ f g h := by
    induction f using Hom.induction
    induction g using Hom.induction
    induction h using Hom.induction
    simp only [Rep.arrow_add_arrow, Rep.arrow_comp_arrow]
    exact congrArg Rep.arrow (Rep.ext (MF.mul_add ..))
  comp_add _ _ _ f g h := by
    induction f using Hom.induction
    induction g using Hom.induction
    induction h using Hom.induction
    simp only [Rep.arrow_add_arrow, Rep.arrow_comp_arrow]
    exact congrArg Rep.arrow (Rep.ext (MF.add_mul ..))

end Add


namespace Hom

theorem rel_mat_id (X : Proj C) : C.Rel (mat (𝟙 X)) X.e := (Rep.id X).rel_mat_arrow
theorem rel_mat_zero : C.Rel (0 : X ⟶ Y).mat 0 := (0 : Rep X Y).rel_mat_arrow

theorem rel_mat_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    C.Rel (f ≫ g).mat (g.mat*f.mat) := by
  have e := (f.rep.comp g.rep).rel_mat_arrow
  rw [← Rep.arrow_comp_arrow, arrow_rep, arrow_rep] at e
  exact e

theorem rel_mat_add (f g : X ⟶ Y) :
    C.Rel (f+g).mat (f.mat+g.mat) := by
  have e := (f.rep+g.rep).rel_mat_arrow
  rw [← Rep.arrow_add_arrow, arrow_rep, arrow_rep] at e
  exact e

theorem rel_mat_neg (f : X ⟶ Y) :
    C.Rel (-f).mat (-f.mat) := by
  have e := (-f.rep).rel_mat_arrow
  rw [← Rep.neg_arrow, arrow_rep] at e
  exact e

theorem rel_mat_sub (f g : X ⟶ Y) :
    C.Rel (f-g).mat (f.mat-g.mat) := by
  have e := (f.rep-g.rep).rel_mat_arrow
  rw [← Rep.arrow_sub_arrow, arrow_rep, arrow_rep] at e
  exact e

theorem eq_zero_iff_small (f : X ⟶ Y) : f = 0 ↔ C.Small f.mat := by
  simpa only [arrow_rep, mat, Rep.zero_mat, Rel, sub_zero, ← zero_eq]
    using Rep.arrow_eq_iff f.rep 0

variable [Exact C]

@[simp] theorem mat_id (X : Proj C) : mat (𝟙 X) = X.e := (rel_mat_id X).eq
@[simp] theorem mat_zero : (0 : X ⟶ Y).mat = 0 := rel_mat_zero.eq
@[simp] theorem mat_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).mat = g.mat*f.mat := (rel_mat_comp ..).eq
@[simp] theorem mat_add (f g : X ⟶ Y) :
    (f+g).mat = f.mat+g.mat := (rel_mat_add ..).eq
@[simp] theorem mat_neg (f : X ⟶ Y) :
    (-f).mat = -f.mat := (rel_mat_neg ..).eq
@[simp] theorem mat_sub (f g : X ⟶ Y) :
    (f-g).mat = f.mat-g.mat := (rel_mat_sub ..).eq

@[simp] theorem right_eq (f : X ⟶ Y) : f.mat*X.e = f.mat := f.right.eq
@[simp] theorem left_eq (f : X ⟶ Y) : Y.e*f.mat = f.mat := f.left.eq

end Hom

/-- A representative of the sandwich of an ambient map. -/
def Rep.project (X Y : Proj C) (a : MF R Y.n X.n) (ha : C.Good a) :
    Rep X Y where
  mat := Y.e * a * X.e
  good := (Y.good.mul ha).mul X.good
  right := by
    rw [MF.mul_assoc]
    exact X.idem'.mul_left (Y.good.mul ha)
  left := by
    rw [← MF.mul_assoc, ← MF.mul_assoc]
    exact (Y.idem'.mul_right ha).mul_right X.good

/-- Sandwich an ambient map by projector matrices. -/
def project (X Y : Proj C) (a : MF R Y.n X.n) (ha : C.Good a) : X ⟶ Y :=
  (Rep.project X Y a ha).arrow

theorem rel_mat_project (a : MF R Y.n X.n) (ha : C.Good a) :
    C.Rel (project X Y a ha).mat (Y.e * a * X.e) :=
  (Rep.project X Y a ha).rel_mat_arrow

@[simp] theorem mat_project [Exact C] (a : MF R Y.n X.n) (ha : C.Good a) :
    (project X Y a ha).mat = Y.e * a * X.e := (rel_mat_project ..).eq

@[simp] theorem project_mat (f : X ⟶ Y) : project X Y f.mat f.good = f :=
  (Hom.eq_iff ..).mpr ((rel_mat_project ..).trans ((f.left.mul_right X.good).trans f.right))

end Proj
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
