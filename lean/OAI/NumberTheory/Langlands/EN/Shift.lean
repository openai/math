module

public import OAI.NumberTheory.Langlands.EN.Piece
public import OAI.NumberTheory.Langlands.Additive

/-!
# Additive gates

An additive label acts on itself by translation. We allow more generally
a shift action on a label. This lets us state upper temperature bounds for
a part, subgroup, etc., as well as for a whole register.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit}
variable {A A' : Lab K} {B C : ALab K}

/-- A shift action of the additive label `B` on `A`. -/
structure Shift (A : Lab K) (B : ALab K) where
  act : A → B → A
  zero : ∀ a, act a 0 = a
  add : ∀ a b b', act a (b + b') = act (act a b) b'
  allowed : IsMap (A.prod B.lab) A (fun x => act x.1 x.2)

namespace Shift

instance : CoeFun (Shift A B) (fun _ => A → B → A) := ⟨act⟩
attribute [coe] act
attribute [simp] zero

@[ext] lemma ext {s t : Shift A B} (h : ∀ a b, s a b = t a b) : s = t := by
  cases s
  cases t
  congr
  exact funext fun a => funext (h a)

variable (s : Shift A B)

lemma isMap {f : A' → A} {g : A' → B} (hf : IsMap A' A f) (hg : IsMap A' B.lab g) :
    IsMap A' A (fun x => s (f x) (g x)) :=
  s.allowed.comp (hf.pair hg)

@[simp] lemma act_neg (a : A) (b : B) : s (s a b) (-b) = a := by
  rw [← s.add, add_neg_cancel, s.zero]

@[simp] lemma act_act_neg (a : A) (b : B) : s (s a (-b)) b = a := by
  rw [← s.add, neg_add_cancel, s.zero]

/-- The regular shift action of an additive label on itself. -/
def reg (B : ALab K) : Shift B.lab B where
  act := (· + ·)
  zero := add_zero
  add := fun _ _ _ => (add_assoc ..).symm
  allowed := B.plus

/-- The shifted gate, on an independent control and target. -/
def fiberGate : FiberGate B.lab A A where
  fiber b := {
    toFun := fun a => s a b
    invFun := fun a => s a (-b)
    left_inv := fun a => s.act_neg a b
    right_inv := fun a => s.act_act_neg a b
  }
  allowed := s.isMap (.snd ..) (.fst ..)

/-- The shifted gate. -/
def gate : Gate (B.lab.prod A) (B.lab.prod A) := s.fiberGate.gate

/-- Shift by a function not affected by the shift. -/
def byMap (f : Map A B.lab) (hf : ∀ a b, f (s a b) = f a) : Gate A A where
  toEquiv := {
    toFun := fun a => s a (f a)
    invFun := fun a => s a (-(f a : B))
    left_inv := fun a => by simp only [hf, act_neg]
    right_inv := fun a => by simp only [hf, act_act_neg]
  }
  isMap' := s.isMap (.id _) f.isMap

@[simp] lemma reg_apply (B : ALab K) (x y : B) : reg B x y = x + y := rfl

@[simp] lemma gate_apply (x : B.lab.prod A) : s.gate x = (x.1, s x.2 x.1) := rfl

@[simp] lemma gate_symm_apply (x : B.lab.prod A) :
    s.gate.symm x = (x.1, s x.2 (-(x.1 : B))) := rfl

@[simp] lemma byMap_apply (f : Map A B.lab) (hf) (a : A) :
    s.byMap f hf a = s a (f a) := rfl

@[simp] lemma byMap_symm_apply (f : Map A B.lab) (hf) (a : A) :
    (s.byMap f hf).symm a = s a (-(f a : B)) := rfl

/-- Restriction along an additive map. -/
def restrict (f : C.Hom B) : Shift A C where
  act a c := s a (f c)
  zero a := by simp only [map_zero, zero]
  add a c c' := by rw [map_add, s.add]
  allowed := s.isMap (.fst ..) (f.isMap.comp (.snd ..))

/-- Pull back an action along a gate on the target. -/
def pull (e : Gate A' A) : Shift A' B where
  act a b := e.symm (s (e a) b)
  zero a := by simp only [zero, Gate.symm_apply_apply]
  add a b b' := by rw [s.add, e.apply_symm_apply]
  allowed := e.symm.isMap.comp (s.isMap (e.isMap.comp (.fst ..)) (.snd ..))

/-- Product action. -/
def prod (t : Shift A' C) : Shift (A.prod A') (B.prod C) where
  act x y := (s x.1 y.1, t x.2 y.2)
  zero x := Prod.ext (s.zero x.1) (t.zero x.2)
  add x y y' := Prod.ext (s.add x.1 y.1 y'.1) (t.add x.2 y.2 y'.2)
  allowed :=
    let hf := IsMap.fst (A.prod A') (B.lab.prod C.lab)
    let hg := IsMap.snd (A.prod A') (B.lab.prod C.lab)
    (s.isMap hf.fst_comp hg.fst_comp).pair (t.isMap hf.snd_comp hg.snd_comp)

/-- Act on the left factor only. -/
def onFst (A' : Lab K) : Shift (A.prod A') B where
  act x b := (s x.1 b, x.2)
  zero x := Prod.ext (s.zero x.1) rfl
  add x b b' := Prod.ext (s.add x.1 b b') rfl
  allowed :=
    let h := IsMap.fst (A.prod A') B.lab
    (s.isMap h.fst_comp (.snd ..)).pair h.snd_comp

/-- Act on the right factor only. -/
def onSnd (A' : Lab K) : Shift (A'.prod A) B :=
  (s.onFst A').pull (.swap ..)

@[simp] lemma restrict_apply (f : C.Hom B) (a : A) (c : C) :
    s.restrict f a c = s a (f c) := rfl

@[simp] lemma pull_apply (e : Gate A' A) (a : A') (b : B) :
    s.pull e a b = e.symm (s (e a) b) := rfl

@[simp] lemma prod_apply (t : Shift A' C) (x : A.prod A') (y : B.prod C) :
    s.prod t x y = (s x.1 y.1, t x.2 y.2) := rfl

@[simp] lemma onFst_apply (x : A.prod A') (b : B) :
    s.onFst A' x b = (s x.1 b, x.2) := rfl

@[simp] lemma onSnd_apply (x : A'.prod A) (b : B) :
    s.onSnd A' x b = (x.1, s x.2 b) := rfl

end Shift

/-- Shift on an additive piece. Specify its group structure `B`. -/
def Piece.shift (B : ALab K) (p : Piece A B.lab) : Shift A B :=
  ((Shift.reg B).onFst p.rest).pull p.coord

lemma Piece.shift_apply (p : Piece A B.lab) (a : A) (b : B) :
    p.shift B a b = p.coord.symm ((p a : B) + b, (p.coord a).2) := rfl

/-- Add a function of one label to another. -/
def shear (B : ALab K) (f : Map A B.lab) : Gate (A.prod B.lab) (A.prod B.lab) :=
  ((Shift.reg B).fiberGate.pull f).gate

@[simp] lemma shear_apply (B : ALab K) (f : Map A B.lab) (x : A.prod B.lab) :
    shear B f x = (x.1, (x.2 : B) + (f x.1 : B)) := rfl

@[simp] lemma shear_symm_apply (B : ALab K) (f : Map A B.lab) (x : A.prod B.lab) :
    (shear B f).symm x = (x.1, (x.2 : B) - (f x.1 : B)) := by rw [sub_eq_add_neg]; rfl

/-- Negation gate. -/
def negGate (B : ALab K) : Gate B.lab B.lab where
  toEquiv := {
    toFun := fun x => -(x : B)
    invFun := fun x => -(x : B)
    left_inv := neg_neg (G := B)
    right_inv := neg_neg (G := B)
  }
  isMap' := B.minus

@[simp] lemma negGate_apply (B : ALab K) (x : B) : negGate B x = -x := rfl

@[simp] lemma negGate_symm (B : ALab K) : (negGate B).symm = negGate B := rfl

end OAI.NumberTheory.Langlands.EN
