module

public import OAI.NumberTheory.EllipticRank.Geo.Rotor

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

namespace Recipe

variable (r : Recipe p) (f : Step p) (a : ℤ) {x z : Slot p} {y : Flash p}

private theorem roll_left :
    Path f (x.roll a) y z ↔ Path f x y z := by
  unfold Slot.roll
  constructor
  · rintro ⟨h,i,j,k⟩
    exact ⟨h,(resident_set ..).mp i,j,by simpa using k⟩
  · rintro ⟨h,i,j,k⟩
    exact ⟨h,(resident_set ..).mpr i,j,by simpa using k⟩

private theorem roll_right :
    Path f x y (z.roll a) ↔ Path f x y z := by
  unfold Slot.roll
  constructor
  · rintro ⟨h,i,j,k⟩
    exact ⟨h,i,(resident_set ..).mp j,by simpa using k⟩
  · rintro ⟨h,i,j,k⟩
    exact ⟨h,i,(resident_set ..).mpr j,by simpa using k⟩

/-- Add global phase. -/
def offset : Recipe p := fun v i j => (r v i j).map (a + ·)

theorem pre :
    p.stock.pre (r.table f) (rotor p a) = (r.offset a).table f := by
  funext z x v
  rw [(rotor.scalar p a).pre_apply (rotor.hit_ne p a x),rotor.hit]
  cases v with
  | inl => simp
  | inr y =>
    simp only [inr,roll_left]
    split
    · simp [jump,offset,Slot.roll,spin_turn]
    · simp

theorem post :
    p.stock.post (rotor p a) (r.table f) = (r.offset a).table f := by
  funext z x v
  obtain ⟨w,rfl⟩ := roll_surj p a z
  rw [(rotor.scalar p a).post_apply (rotor.hit_ne p a w),rotor.hit]
  cases v with
  | inl => simp
  | inr y =>
    simp only [inr,roll_right]
    split
    · simp [jump,offset,Slot.roll,turn_spin]
    · simp

/-- Recipe gate commutes with global phase shift. -/
theorem lock :
    p.stock.pre (r.table f) (rotor p a) = p.stock.post (rotor p a) (r.table f) := by
  rw [pre,post]

def filter (P : Flash p → Prop) : Recipe p :=
  fun v i j => if P v then r v i j else none

theorem table_filter (P : Flash p → Prop) :
    (r.filter P).table f z x (.inr y) = if P y then r.table f z x (.inr y) else 0 := by
  by_cases h : P y <;> simp [inr,jump,filter,h]

theorem plus {P Q R : Flash p → Prop}
    (e : ∀ v, R v ↔ P v ∨ Q v) (disj : ∀ v, P v → ¬ Q v) :
    (r.filter R).table f = (r.filter P).table f + (r.filter Q).table f := by
  funext z x v
  cases v with
  | inl => simp
  | inr y =>
    by_cases h : P y
    · simp [table_filter,e,h,disj y h]
    · simp [table_filter,e,h]

theorem full : r.filter (fun _ => True) = r := by funext v i j; simp [filter]

theorem empty : (r.filter (fun _ => False)).table f = 0 := by
  funext z x v
  cases v <;> simp [table_filter]

/-- Instruction subset on labels designed for one step. -/
def slice := r.filter (fun v => v.step = f)

/-- Add a phase per slice. -/
def tint (k : Step p → ℤ) : Recipe p := fun v => r.offset (k v.step) v

theorem slice_tint (k : Step p → ℤ) :
    (r.tint k).slice f = (r.slice f).offset (k f) := by
  funext v i j
  by_cases h : v.step = f <;> simp [slice,filter,tint,offset,h]

end Recipe

def Rotates (P : Scope p) := ∀ (x : Slot p) a, P x → P (x.roll a)

theorem Rotates.sends {P : Scope p} (h : Rotates P) (a : ℤ) (z x : Slot p)
    (e : rotor p a z x ≠ 0) (hx : P x) : P z :=
  (rotor.edge .. |>.mp e) ▸ h x a hx

theorem rotates {X : Mask p} (h : ∀ (x : Node p) k, X x → X (x.set k)) :
    Rotates (Seat X) := by
  rintro x a ⟨s,hx⟩
  simp [Seat,Slot.roll,s,h _ _ hx]

namespace Step

variable (f : Step p)

theorem rotates_input : Rotates (Seat f.input) := rotates fun _ _ h => h
theorem rotates_output : Rotates (Seat f.output) := rotates fun _ _ h => h
theorem rotates_head : Rotates (Seat f.head) := rotates fun _ _ h => h

end Step
end OAI.NumberTheory.EllipticRank.Geo
