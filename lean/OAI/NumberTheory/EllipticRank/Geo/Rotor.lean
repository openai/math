module

public import OAI.NumberTheory.EllipticRank.Geo.Recipe
public import OAI.NumberTheory.EllipticRank.Geo.Switch

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

def Node.set (x : Node p) (k : Phase p) : Node p :=
  Node.run x.s x.lane k x.grid

def Slot.set : Slot p → Phase p → Slot p
  | .inl (f,⟨x,i⟩), k => hub f ⟨x.set k,i⟩
  | .inr (b,x), k => stageSlot b (x.set k)

namespace Slot

@[simp] theorem node_set (x : Slot p) (k) : (x.set k).node = x.node.set k := by cases x <;> rfl

@[simp] theorem ph_set (x : Slot p) (k) : (x.set k).ph = k := by cases x <;> rfl

@[simp] theorem tape_set (x : Slot p) (k) : (x.set k).tape = x.tape := by cases x <;> rfl

@[simp] theorem booth_set (x : Slot p) (k) : (x.set k).booth = x.booth := by cases x <;> rfl

@[simp] theorem house_set (x : Slot p) (k) : (x.set k).house = x.house := by cases x <;> rfl

@[simp] theorem set_self (x : Slot p) : x.set x.ph = x := by cases x <;> rfl

@[simp] theorem set_set (x : Slot p) (k t) : (x.set k).set t = x.set t := by cases x <;> rfl

@[simp] theorem owns_set (b : Batch p) (x : Slot p) (k) : b.Owns (x.set k) ↔ b.Owns x := by
  cases x with
  | inl => exact iff_of_false (by intro h; cases h) (by intro h; cases h)
  | inr v =>
    rcases v with ⟨c,w⟩
    change (stageSlot c (w.set k) = stageSlot b (w.set k)) ↔ stageSlot c w = stageSlot b w
    simp [stageSlot]

end Slot

theorem resident_set (b : Batch p) (s) (x : Slot p) (k) :
    Resident b s (x.set k) ↔ Resident b s x := by
  simp only [Resident,Slot.owns_set,Slot.node_set]
  rfl

def Slot.roll (x : Slot p) (a : ℤ) := x.set (spin a x.ph)

@[simp] theorem Slot.unroll (x : Slot p) (a) : (x.roll a).roll (-a) = x := by simp [roll]

@[simp] theorem Slot.unroll' (x : Slot p) (a) : (x.roll (-a)).roll a = x := by simp [roll]

theorem Slot.roll_add (x : Slot p) (a b) : x.roll (a+b) = (Slot.roll x b).roll a := by
  simp [roll,spin_add]

theorem roll_surj (p : Stage) (a) : Function.Surjective (fun x : Slot p => x.roll a) :=
  fun x => ⟨_,x.unroll' a⟩

/-- Global signed phase shift. -/
def rotor (p : Stage) (a : ℤ) : ChipScalar p :=
  fun z x => if z = x.roll a then twist a x.ph else 0

namespace rotor

variable (p : Stage) (a b : ℤ)

theorem hit (x) : rotor p a (x.roll a) x = twist a x.ph := ite_eq_left rfl

theorem hit_ne (x) : rotor p a (x.roll a) x ≠ 0 := by rw [hit]; simp

theorem edge {z x} : rotor p a z x ≠ 0 ↔ z = x.roll a := by simp [rotor]

theorem scalar : Scalar p.stock (rotor p a) where
  trit z x := by unfold rotor; split <;> simp
  row {z x x'} h h' := by
    rw [edge] at h h'
    rw [←Slot.unroll x a,←Slot.unroll x' a, ←h, ←h']
  col h h' := by rw [edge] at h h'; exact h.trans h'.symm
  color h := by
    rw [edge] at h
    rw [h]
    exact color_of (Slot.booth_set ..)

theorem zero : rotor p 0 = p.stock.identity := by
  funext z x
  simp [rotor,Stock.identity,Slot.roll]

theorem period : rotor p (2*p.half*a) = p.stock.identity := by
  funext z x
  simp [rotor,Stock.identity,Slot.roll,spin_period]

theorem half : rotor p p.half = -p.stock.identity := by
  funext z x
  simp [rotor,Stock.identity,Slot.roll,spin_half]
  split <;> simp

theorem add : rotor p (a+b) = p.stock.mul (rotor p a) (rotor p b) := by
  funext z x
  rw [(scalar p b).mul_right (hit_ne p b x),hit]
  simp [rotor,Slot.roll_add,twist_add,(show (Slot.roll x b).ph = _ from Slot.ph_set ..),ite_mul]

end rotor
end OAI.NumberTheory.EllipticRank.Geo
