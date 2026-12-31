module

public import OAI.Geometry.PlaneColoring.Angular.Setup

/-! Slot shifts and frame changes for tunes. -/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Angular
open Pipes Book

namespace SlotId

def plus (i j : SlotId) : SlotId :=
  if i.ult (6-j) then i+j else i-(6-j)

def reflect (r : Bool) (i : SlotId) : SlotId :=
  if r then i.flip else i

theorem plus_valid {i j : SlotId} : i.valid → j.valid → (i.plus j).valid := by
  revert i j; decide

theorem flip_valid {i : SlotId} : i.valid → i.flip.valid := by
  revert i; decide

theorem reflect_valid (r : Bool) {i : SlotId} : i.valid → (reflect r i).valid := by
  revert i r; decide

theorem plus_ang {i j : SlotId} (hi : i.valid) (hj : j.valid) :
    ((i.plus j).toNat : Ang) = (i.toNat : Ang) + j.toNat := by
  have h : (i.plus j).toNat = i.toNat + j.toNat ∨
      (i.plus j).toNat + 6 = i.toNat + j.toNat := by
    revert i j; decide
  rw [← Nat.cast_add]
  rcases h with h | h
  · rw [h]
  · rw [← h, Nat.cast_add, Nat.cast_ofNat, six_eq_zero, add_zero]

theorem flip_ang {i : SlotId} (hi : i.valid) :
    (i.flip.toNat : Ang) = -(i.toNat : Ang) := by
  rw [eq_neg_iff_add_eq_zero, ← plus_ang (flip_valid hi) hi,
    show i.flip.plus i = 0 from by revert i; decide]
  simp

end SlotId

namespace Six

variable {α : Type}

def rot (x : Six α) (i : SlotId) : Six α :=
  of fun j => x.get (i.plus j)

theorem get_of (f : SlotId → α) {j : SlotId} (hj : j.valid) :
    (of f).get j = f j := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
    revert j; decide
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem get_rot (x : Six α) (i : SlotId) {j : SlotId} (hj : j.valid) :
    (x.rot i).get j = x.get (i.plus j) :=
  get_of _ hj

theorem ext {x y : Six α} (h : ∀ j : SlotId, j.valid → x.get j = y.get j) :
    x = y := by
  cases x; cases y
  rw [mk.injEq]
  exact ⟨h 0 rfl, h 1 rfl, h 2 rfl, h 3 rfl, h 4 rfl, h 5 rfl⟩

end Six

@[simp] theorem shift_zero (g : GI) (a : Ang) : shift g a 0 = a := by
  simp [shift]

theorem shift_shift (g : GI) (a : Ang) {i j : SlotId} (hi : i.valid) (hj : j.valid) :
    shift g (shift g a i) j = shift g a (i.plus j) := by
  rw [shift, shift, shift, SlotId.plus_ang hi hj, add_assoc, Frame.sgn_add]

theorem shift_reflect (g h : GI) (a : Ang) {i : SlotId} (hi : i.valid) :
    shift g a (i.reflect (xor h.rev g.rev)) = shift h a i := by
  cases hh : h.rev <;> cases hg : g.rev <;>
    simp [SlotId.reflect, shift, Frame.sgn, hg, hh, SlotId.flip_ang hi]

variable {H : Cover} {s : Score H}

theorem tune_get (v : View s) (a : Ang) {j : SlotId} (hj : j.valid) :
    (tune v a).get j = v.pipe (shift v.f a j) :=
  Six.get_of _ hj

@[simp] theorem tune_get_zero (v : View s) (a : Ang) :
    (tune v a).get 0 = v.pipe a := by
  rw [tune_get v a (show (0 : SlotId).valid from rfl), shift_zero]

theorem tune_rot (v : View s) (a : Ang) {i : SlotId} (hi : i.valid) :
    (tune v a).rot i = tune v (shift v.f a i) := by
  apply Six.ext
  intro j hj
  rw [Six.get_rot _ _ hj, tune_get _ _ (SlotId.plus_valid hi hj),
      tune_get _ _ hj, shift_shift _ _ hi hj]

theorem tune_delta [Sound] [Census s] (v w : View s) (h : v.x = w.x) (a : Ang) :
    (tune v a).turn (v.delta w) = tune w a := by
  have hr : (v.delta w).rev = xor w.f.rev v.f.rev := by
    rw [← GI.rev_frame, View.frame_delta]; rfl
  apply Six.ext
  intro j hj
  rw [Tune.turn, Six.get_of _ hj]
  change (v.delta w).q ((tune v a).get (j.reflect _)) = _
  rw [hr, tune_get _ _ (SlotId.reflect_valid _ hj), tune_get _ _ hj,
    shift_reflect _ _ _ hj, View.pipe_delta _ _ h]

end OAI.Geometry.PlaneColoring.Angular
