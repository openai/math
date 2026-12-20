module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxDefs
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.GoodSet
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Defs

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open Sheet

/-- Indexing radix shifts by a prime and two width endpoints. -/
structure RadialE where
  p : Nat.Primes
  src : ℝ
  tgt : ℝ

abbrev radialNet : Net := ⟨ℝ, RadialE, RadialE.src, RadialE.tgt⟩

/-- Restriction quiver vertices. -/
inductive SlotV
  | tape (w : ℝ)
  | slot (B : Box) (w : ℝ)

/-- Restriction quiver edges. -/
inductive SlotE
  | tape (e : RadialE)
  | slot (B : Box) (e : RadialE)
  | eval (B : Box) (w : ℝ)
  | res (B A : Box) (w : ℝ)

@[reducible] def SlotE.src : SlotE → SlotV
  | .tape e => .tape e.src
  | .slot B e => .slot B e.src
  | .eval _ w => .tape w
  | .res B _ w => .slot B w

@[reducible] def SlotE.tgt : SlotE → SlotV
  | .tape e => .tape e.tgt
  | .slot B e => .slot B e.tgt
  | .eval B w => .slot B w
  | .res _ A w => .slot A w

abbrev rfNet : Net := ⟨SlotV, SlotE, SlotE.src, SlotE.tgt⟩

namespace Sheet

abbrev Radial (C : Sheet) := C.Table radialNet
abbrev RF (C : Sheet) := C.Table rfNet

namespace Table

variable {C : Sheet}

abbrev rad (X : C.Radial) (p : Nat.Primes) (u v : ℝ) : C.Arr :=
  X.arr ⟨p,u,v⟩

abbrev tape (F : C.RF) : C.Radial where
  obj w := F.obj (.tape w)
  arr e := F.arr (.tape e)

abbrev slot (F : C.RF) (B : Box) : C.Radial where
  obj w := F.obj (.slot B w)
  arr e := F.arr (.slot B e)

abbrev T (F : C.RF) (w : ℝ) : C.Ob :=
  F.obj (.tape w)

abbrev S (F : C.RF) (B : Box) (w : ℝ) : C.Ob :=
  F.obj (.slot B w)

abbrev eval (F : C.RF) (B : Box) (w : ℝ) : C.Arr :=
  F.arr (.eval B w)

abbrev res (F : C.RF) (B A : Box) (w : ℝ) : C.Arr :=
  F.arr (.res B A w)

variable {X Y : C.Radial} {F F' : C.RF}

namespace Valid

theorem rad (h : X.Valid) (p : Nat.Primes) (u v : ℝ) : X.rad p u v :ₒ X.obj u ⟶ X.obj v :=
  h _

theorem tape (h : F.Valid) : F.tape.Valid := fun e ↦ h (.tape e)

theorem slot (h : F.Valid) (B : Box) : (F.slot B).Valid := fun e ↦ h (.slot B e)

theorem eval (h : F.Valid) (B : Box) (w : ℝ) : F.eval B w :ₒ F.T w ⟶ F.S B w :=
  h _

theorem res (h : F.Valid) (B A : Box) (w : ℝ) :
    F.res B A w :ₒ F.S B w ⟶ F.S A w :=
  h _

end Valid

structure RadialLaws (X : C.Radial) (P : GoodSet) : Prop where
  valid : X.Valid
  rad_zero {p : Nat.Primes} {u v : ℝ} (h : ¬ (p ∈ P ∧ u ≤ v)) :
    X.rad p u v = (X.obj u).zero (X.obj v)
  rad_self {p : Nat.Primes} (hp : p ∈ P) (u : ℝ) :
    X.rad p u u = (X.obj u).id
  rad_comp (p : Nat.Primes) {u v w : ℝ} (hu : u ≤ v) (hv : v ≤ w) :
    X.rad p v w ⊚ X.rad p u v = X.rad p u w
  /-- Commuting square. We require this also in the (automatic) invalid-parameter case. -/
  rad_comm (p q : Nat.Primes) {u v v' w : ℝ} (h : v - u = w - v') :
    X.rad q v w ⊚ X.rad p u v = X.rad p v' w ⊚ X.rad q u v'

structure RFLaws (F : C.RF) (P : GoodSet) : Prop where
  tape_laws : F.tape.RadialLaws P
  slot_laws (B : Box) : (F.slot B).RadialLaws P
  eval_hom (B : Box) : F.tape.IsHom (F.slot B) (F.eval B)
  res_hom (B A : Box) : (F.slot B).IsHom (F.slot A) (F.res B A)
  res_zero {B A : Box} (h : ¬ A ≤ B) (w : ℝ) :
    F.res B A w = (F.S B w).zero (F.S A w)
  res_self (B : Box) (w : ℝ) :
    F.res B B w = (F.S B w).id
  res_comp {B A D : Box} (ha : A ≤ B) (hd : D ≤ A) (w : ℝ) :
    F.res A D w ⊚ F.res B A w = F.res B D w
  res_eval {B A : Box} (ha : A ≤ B) (w : ℝ) :
    F.res B A w ⊚ F.eval B w = F.eval A w

theorem RFLaws.valid {P : GoodSet} (h : F.RFLaws P) : F.Valid
  | .tape e => h.tape_laws.valid e
  | .slot B e => (h.slot_laws B).valid e
  | .eval B w => (h.eval_hom B).on w
  | .res B A w => (h.res_hom B A).on w

namespace IsHom

theorem rad {m : ℝ → C.Arr} (hm : X.IsHom Y m) (p : Nat.Primes) (u v : ℝ) :
    m v ⊚ X.rad p u v = Y.rad p u v ⊚ m u :=
  hm.comm ⟨p,u,v⟩

variable {m : SlotV → C.Arr} (hm : F.IsHom F' m)
include hm

theorem tape : F.tape.IsHom F'.tape (fun w ↦ m (.tape w)) :=
  ⟨fun _ ↦ hm.on _, fun _ ↦ hm.comm (.tape _)⟩

theorem slot (B : Box) : (F.slot B).IsHom (F'.slot B) (fun w ↦ m (.slot B w)) :=
  ⟨fun _ ↦ hm.on _, fun _ ↦ hm.comm (.slot B _)⟩

theorem eval (B : Box) (w : ℝ) :
    m (.slot B w) ⊚ F.eval B w = F'.eval B w ⊚ m (.tape w) :=
  hm.comm _

theorem res (B A : Box) (w : ℝ) :
    m (.slot A w) ⊚ F.res B A w = F'.res B A w ⊚ m (.slot B w) :=
  hm.comm _

end IsHom

theorem isHom_radial {m : ℝ → C.Arr}
    (on : ∀ u, m u :ₒ X.obj u ⟶ Y.obj u)
    (rad : ∀ p u v, m v ⊚ X.rad p u v = Y.rad p u v ⊚ m u) :
    X.IsHom Y m :=
  ⟨on, fun _ ↦ rad _ _ _⟩

theorem isHom_rf {m : SlotV → C.Arr}
    (tape : F.tape.IsHom F'.tape (fun w ↦ m (.tape w)))
    (slot : ∀ B, (F.slot B).IsHom (F'.slot B) (fun w ↦ m (.slot B w)))
    (eval : ∀ B w, m (.slot B w) ⊚ F.eval B w = F'.eval B w ⊚ m (.tape w))
    (res : ∀ B A w, m (.slot A w) ⊚ F.res B A w = F'.res B A w ⊚ m (.slot B w)) :
    F.IsHom F' m where
  on
    | .tape w => tape.on w
    | .slot B w => (slot B).on w
  comm
    | .tape e => tape.comm e
    | .slot B e => (slot B).comm e
    | .eval B w => eval B w
    | .res B A w => res B A w

theorem ext_radial
    (obj : ∀ w, X.obj w = Y.obj w)
    (rad : ∀ p u v, X.rad p u v = Y.rad p u v) : X = Y :=
  Table.ext (funext obj) (funext fun _ ↦ rad ..)

theorem ext_rf
    (tape : F.tape = F'.tape)
    (slot : ∀ B, F.slot B = F'.slot B)
    (eval : ∀ B w, F.eval B w = F'.eval B w)
    (res : ∀ B A w, F.res B A w = F'.res B A w) :
    F = F' := by
  apply Table.ext
  · funext v
    cases v with
    | tape w => exact congrArg (fun X : C.Radial ↦ X.obj w) tape
    | slot B w => exact congrArg (fun X : C.Radial ↦ X.obj w) (slot B)
  · funext e
    cases e with
    | tape e => exact congrArg (fun X : C.Radial ↦ X.arr e) tape
    | slot B e => exact congrArg (fun X : C.Radial ↦ X.arr e) (slot B)
    | eval B w => exact eval B w
    | res B A w => exact res B A w

end Table

namespace Radial
variable {C : Sheet}

def make (obj : ℝ → C.Ob) (rad : Nat.Primes → ℝ → ℝ → C.Arr) : C.Radial where
  obj := obj
  arr e := rad e.p e.src e.tgt

variable (x : ℝ → C.Ob) (r : Nat.Primes → ℝ → ℝ → C.Arr)

@[simp] theorem obj_make : (make x r).obj = x := rfl
@[simp] theorem rad_make (p : Nat.Primes) (u v : ℝ) : (make x r).rad p u v = r p u v := rfl

end Radial

namespace RF
variable {C : Sheet}

def make (tape : C.Radial) (slot : Box → C.Radial) (eval : Box → ℝ → C.Arr)
    (res : Box → Box → ℝ → C.Arr) : C.RF where
  obj
    | .tape w => tape.obj w
    | .slot B w => (slot B).obj w
  arr
    | .tape e => tape.arr e
    | .slot B e => (slot B).arr e
    | .eval B w => eval B w
    | .res B A w => res B A w

variable (t : C.Radial) (s : Box → C.Radial) (e : Box → ℝ → C.Arr)
    (r : Box → Box → ℝ → C.Arr)

@[simp] theorem tape_make : (make t s e r).tape = t := rfl
@[simp] theorem slot_make (B : Box) : (make t s e r).slot B = s B := rfl
@[simp] theorem T_make (w : ℝ) : (make t s e r).T w = t.obj w := rfl
@[simp] theorem S_make (B : Box) (w : ℝ) : (make t s e r).S B w = (s B).obj w := rfl
@[simp] theorem eval_make (B : Box) (w : ℝ) : (make t s e r).eval B w = e B w := rfl
@[simp] theorem res_make (B A : Box) (w : ℝ) : (make t s e r).res B A w = r B A w := rfl

end RF
end Sheet
end OAI.NumberTheory.BSD.RADCOM
