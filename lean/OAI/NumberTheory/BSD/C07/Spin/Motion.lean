module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Voice
public import OAI.NumberTheory.BSD.C07.Spin.Charge

/-!
# Motion (raw data)

A Motion changes the axis action of gated Voices, over a fixed
additive functor. This file contains the data, not validity conditions;
it does not depend on the section algebra/API.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.Spin
open C07

variable {C D : Stage}

/-- A Voice equipped with gates. -/
@[ext] structure GVoice (X : ℚ → C.Obj) extends Voice X where
  gate (A : Gate) (d : ℚ) : X d ⟶ₒ X d

namespace GVoice

variable {X : ℚ → C.Obj} (v : GVoice X)

def shift (s : ℚ) : GVoice (fun d => X (d + s)) where
  toVoice := v.toVoice.shift s
  gate A d := v.gate A (d + s)

@[simp] theorem shift_toVoice (s) : (v.shift s).toVoice = v.toVoice.shift s := rfl
@[simp] theorem shift_gate (s A d) : (v.shift s).gate A d = v.gate A (d + s) := rfl

def push (F : AddFun C D) : GVoice (fun d => F.obj (X d)) where
  toVoice := v.toVoice.push F
  gate A d := F.map (v.gate A d)

@[simp] theorem push_toVoice (F : AddFun C D) :
    (v.push F).toVoice = v.toVoice.push F := rfl
@[simp] theorem push_gate (F : AddFun C D) (A d) :
    (v.push F).gate A d = F.map (v.gate A d) := rfl

end GVoice

/-- A Duet equipped with gates. -/
@[ext] structure GDuet (X : ℚ → ℚ → C.Obj) extends Duet X where
  gate (A : Gate) (d e : ℚ) : X d e ⟶ₒ X d e

namespace GDuet

variable {X : ℚ → ℚ → C.Obj} (u : GDuet X)

/-- The gated first Voice. -/
def va (e : ℚ) : GVoice (fun d => X d e) where
  toVoice := u.a e
  gate A d := u.gate A d e

/-- The gated second Voice. -/
def vb (d : ℚ) : GVoice (fun e => X d e) where
  toVoice := u.b d
  gate A e := u.gate A d e

@[simp] theorem va_toVoice (e) : (u.va e).toVoice = u.a e := rfl
@[simp] theorem va_gate (e A d) : (u.va e).gate A d = u.gate A d e := rfl
@[simp] theorem vb_toVoice (d) : (u.vb d).toVoice = u.b d := rfl
@[simp] theorem vb_gate (d A e) : (u.vb d).gate A e = u.gate A d e := rfl

def swap : GDuet (fun e d => X d e) where
  toDuet := u.toDuet.swap
  gate A e d := u.gate A d e

@[simp] theorem swap_swap : u.swap.swap = u := rfl
theorem swap_va (d) : u.swap.va d = u.vb d := rfl
theorem swap_vb (e) : u.swap.vb e = u.va e := rfl

end GDuet

/-- Changes the Voice of a GVoice. Typically, validity will require
naturality (for families of arrows intertwining both action and gates).
Underlying objects just use the ambient functor (over which naturality
will also be expressed). -/
structure Motion (F : AddFun C D) where
  run {X : ℚ → C.Obj} (p : Set ℚ) (v : GVoice X) : Voice (fun d => F.obj (X d))

/-- Two actions and gates on each of a family of grids. -/
structure Mosaic (C : Stage) where
  p : Set ℚ
  r : Set ℚ
  obj : Gate → ℚ → ℚ → C.Obj
  act (A : Gate) : GDuet (obj A)

namespace Motion

/-- Motion using just functor application. -/
def still (F : AddFun C D) : Motion F where
  run _ v := v.toVoice.push F

variable {F : AddFun C D} (m n : Motion F) {V : ℚ → C.Obj} {X : ℚ → ℚ → C.Obj}

/-- Play the motion and re-equip with gates. -/
def play (p : Set ℚ) (v : GVoice V) : GVoice (fun d => F.obj (V d)) where
  toVoice := m.run p v
  gate A d := F.map (v.gate A d)

@[simp] theorem play_toVoice (p) (v : GVoice V) :
    (m.play p v).toVoice = m.run p v := rfl

@[simp] theorem play_gate (p) (v : GVoice V) (A d) :
    (m.play p v).gate A d = F.map (v.gate A d) := rfl

/-- Play two motions. -/
def both (p r : Set ℚ) (u : GDuet X) : GDuet (fun d e => F.obj (X d e)) where
  a e := m.run p (u.va e)
  b d := n.run r (u.vb d)
  gate A d e := F.map (u.gate A d e)

theorem both_va (p r) (u : GDuet X) (e) :
    (m.both n p r u).va e = m.play p (u.va e) := rfl
theorem both_vb (p r) (u : GDuet X) (d) :
    (m.both n p r u).vb d = n.play r (u.vb d) := rfl

@[simp] theorem both_a (p r) (u : GDuet X) (e) :
    (m.both n p r u).a e = m.run p (u.va e) := rfl
@[simp] theorem both_b (p r) (u : GDuet X) (d) :
    (m.both n p r u).b d = n.run r (u.vb d) := rfl
@[simp] theorem both_gate (p r) (u : GDuet X) (A d e) :
    (m.both n p r u).gate A d e = F.map (u.gate A d e) := rfl

/-- Move just the first Voice of a duet. -/
def first (p : Set ℚ) (u : GDuet X) : GDuet (fun d e => F.obj (X d e)) where
  a e := m.run p (u.va e)
  b d := (u.b d).push F
  gate A d e := F.map (u.gate A d e)

@[simp] theorem first_a (p) (u : GDuet X) (e) :
    (m.first p u).a e = m.run p (u.va e) := rfl
@[simp] theorem first_b (p) (u : GDuet X) (d) :
    (m.first p u).b d = (u.b d).push F := rfl
@[simp] theorem first_gate (p) (u : GDuet X) (A d e) :
    (m.first p u).gate A d e = F.map (u.gate A d e) := rfl

/-- Move first action on a Mosaic. -/
def mosaic (L : Mosaic C) : Mosaic D where
  p := L.p
  r := L.r
  obj A d e := F.obj (L.obj A d e)
  act A := m.first L.p (L.act A)

end Motion
end OAI.NumberTheory.BSD.Spin
