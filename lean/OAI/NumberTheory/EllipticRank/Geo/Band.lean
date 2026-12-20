module

public import OAI.NumberTheory.EllipticRank.Geo.Recipe
public import OAI.NumberTheory.EllipticRank.Geo.Switch

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

namespace Node

def change (x : Node p) (u : Celluloid p) : Node p :=
  if h : On x.s u then run x.s ⟨u,h⟩ x.phase x.grid else x

@[simp] theorem s_change (x : Node p) (u) : (x.change u).s = x.s := by
  unfold change; split <;> rfl

@[simp] theorem phase_change (x : Node p) (u) : (x.change u).phase = x.phase := by
  unfold change; split <;> rfl

theorem tape_change (x : Node p) {u} (h : On x.s u) : (x.change u).tape = u := by
  rw [change,dite_eq_left h]

theorem change_back (x : Node p) (u) : (x.change u).change x.tape = x := by
  conv_lhs => arg 1; unfold change
  split <;> rw [change,dite_eq_left x.on]

end Node

namespace Slot

def change (x : Slot p) (u : Celluloid p) : Slot p :=
  Sum.elim Sum.inl (fun v => stageSlot v.1 (v.2.change u)) x

@[simp] theorem booth_change (x : Slot p) (u) : (x.change u).booth = x.booth := by
  cases x with
  | inl => rfl
  | inr v =>
    change (stageSlot v.1 (v.2.change u)).booth = _
    unfold Node.change
    split <;> rfl

@[simp] theorem s_change (x : Slot p) (u) : (x.change u).node.s = x.node.s := by
  cases x; exact rfl
  exact Node.s_change ..

@[simp] theorem ph_change (x : Slot p) (u) : (x.change u).ph = x.ph := by
  cases x; exact rfl
  exact Node.phase_change ..

@[simp] theorem house_change (x : Slot p) (u) : (x.change u).house = x.house := by
  cases x <;> rfl

@[simp] theorem resident_change (b : Batch p) s (x : Slot p) (u) :
    Resident b s (x.change u) ↔ Resident b s x := by
  simp only [Resident,s_change]
  cases x with
  | inl => rfl
  | inr v =>
    rcases v with ⟨_,_⟩
    simp [change,Batch.Owns,stageSlot,node]

theorem tape_change (x : Slot p) (hx : x.house = false) {u} (h : On x.node.s u) :
    (x.change u).tape = u := by
  cases x
  · contradiction
  · exact Node.tape_change _ h

theorem change_back (x : Slot p) (u) : (x.change u).change x.tape = x := by
  cases x with
  | inl => rfl
  | inr v => exact congrArg (stageSlot v.1) (Node.change_back v.2 u)

end Slot

def band (i w k : ℕ) := i ≤ k ∧ k-i < w

theorem band_zero {w k} : band 0 w k ↔ k < w := by simp [band]

/-- Within a state seat, band mask on one block. -/
def ribbon (s : Board p) (a : Block) (i w : ℕ) : Scope p :=
  fun x => Seat (scene s) x ∧ band i w (a.read x.tape)

theorem ribbon_zero (f : Step p) s w :
    ribbon s f.a 0 w = Seat (f.clip s w) := by
  funext x
  simp [ribbon,band_zero,Seat,scene,and_assoc,Step.clip,Slot.tape]

/-- Block digit exposed and requested band fits. -/
def FitsBand (s : Board p) (a : Block) (i w : ℕ) :=
  ∃ n pool, Cylinder s a n pool ∧ i+w ≤ n

namespace Band

variable {s : Board p} {a : Block} {i j w : ℕ} {x : Slot p}

def key (a : Block) (i j : ℕ) (x : Slot p) := j + (a.read x.tape - i)

def go (a : Block) (i j : ℕ) (x : Slot p) :=
  x.change (a.put (key a i j x) x.tape)

theorem goes (h : FitsBand s a j w) (hx : ribbon s a i w x) :
    (go a i j x).tape = a.put (key a i j x) x.tape ∧
    a.read (go a i j x).tape = key a i j x := by
  obtain ⟨n,pool,c,le⟩ := h
  have lt : key a i j x < n := lt_of_lt_of_le (Nat.add_lt_add_left hx.2.2 _) le
  unfold go
  rw [x.tape_change hx.1.1]
  · exact ⟨rfl,a.read_put (lt.trans_le c.bound) _⟩
  · have e : x.node.s = s := hx.1.2
    rw [e]
    exact c.put c (e ▸ x.node.on) lt

theorem maps (h : FitsBand s a j w) (hx : ribbon s a i w x) :
    ribbon s a j w (go a i j x) := by
  refine ⟨by simpa [go,Seat,scene] using hx.1,?_⟩
  rw [(goes h hx).2]
  simpa [key,band] using hx.2.2

theorem back (h : FitsBand s a j w) (hx : ribbon s a i w x) :
    go a j i (go a i j x) = x := by
  have key' : key a j i (go a i j x) = a.read x.tape := by
    rw [key,(goes h hx).2,key,Nat.add_sub_cancel_left,Nat.add_sub_of_le hx.2.1]
  rw [go,key',(goes h hx).1,Block.put_put,Block.put_read]
  exact x.change_back _

end Band

variable {s : Board p} {a : Block} {i j w : ℕ}

/-- Switch shifting the exposed block digit to another band. -/
def ferry (h : FitsBand s a i w) (e : FitsBand s a j w) : Switch p where
  toFun := Band.go a i j
  invFun := Band.go a j i
  source := {x | ribbon s a i w x}
  target := {x | ribbon s a j w x}
  map_source' _ hx := Band.maps e hx
  map_target' _ hx := Band.maps h hx
  left_inv' _ hx := Band.back e hx
  right_inv' _ hx := Band.back h hx
  booth _ := Slot.booth_change ..
theorem band_part {k : ℕ} (h : band (i*w) w k) : k/w = i := by
  obtain ⟨e,l⟩ := h
  have pos : 0 < w := Nat.zero_le _ |>.trans_lt l
  conv_lhs => rw [← Nat.add_sub_of_le e,mul_comm i,add_comm (w*i),Nat.add_mul_div_left _ _ pos]
  rw [mul_comm w,Nat.div_eq_of_lt l,zero_add]

theorem band_has {k m : ℕ} (h : k < m*w) : ∃ i : Fin m, band (i.val*w) w k := by
  have pos : 0 < w := pos_of_mul_pos_right ((Nat.zero_le k).trans_lt h) (Nat.zero_le _)
  refine ⟨⟨k/w,(Nat.div_lt_iff_lt_mul pos).mpr h⟩,Nat.div_mul_le_self _ _,?_⟩
  simpa [Nat.mod_eq_sub_mul_div,mul_comm] using Nat.mod_lt k pos

theorem band_fit (m : ℕ) (i : Fin m) : i.val*w + w ≤ m*w := by
  rw [←Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt

end OAI.NumberTheory.EllipticRank.Geo
