module

public import OAI.NumberTheory.Langlands.EN.Em.Lattice
import OAI.NumberTheory.Langlands.FlagGrade
import OAI.NumberTheory.Langlands.EN.HeatSolar

/-!
# Graded transport of emitters along a heat-preserving similarity

For the small→external inclusion and also for replica inclusion
(the latter may have nontrivial scale factor).
Instead of comparing heated products to see preservation of grades,
use emission arrows for the two one-sided inequalities. Longitudes
of both grades match by entropy preservation (up to known scale).
In particular, for the replica inclusion, we need no emitter theory
in the *source*, only hypotheses of emitted grades.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
open Lab EN ALab

namespace Least

variable {K : LabelKit}

structure Ferry (G H : Geo K) where
  lift {A} : State G A → State H A
  push {A B} (e : Gate A B) (x) : lift (push e x) = push e (lift x)
  tens {A B} (x : State G A) (y : State G B) : lift (x ⊗ₑ y) = lift x ⊗ₑ lift y
  anchor (A t) : lift (anchor G A t) = anchor H A t

namespace Ferry

variable {G H : Geo K} {A B : Lab K} {X Y Z : ALab K} (F : Ferry G H)
attribute [simp] tens push anchor

@[simp] theorem zero (A) : F.lift (0 : State G A) = 0 := by simpa using F.anchor A 0

structure Like (F : Ferry G H) (c : ℝ) : Prop where
  scale {A : Lab K} (x y : State G A) :
    dist (F.lift x) (F.lift y) ^ 2 = c * dist x y ^ 2

theorem emit {x : State G A} {y : State G Y.lab} {f}
    (h : Emit Y f x y) : Emit Y f (F.lift x) (F.lift y) := by
  unfold Emit at *
  rw [← F.tens, ← F.push, h]

theorem caps {x : State G Y.lab} {a b}
    (h : Caps Y x a b) : Caps Y (F.lift x) a b := by
  refine ⟨h.le, ?_, ?_⟩
  · simpa only [Low, anchor] using F.emit h.low
  · unfold High
    rw [← F.anchor, ← F.tens, ← F.push, h.high]

def em (x : Em G Y) : Em H Y := by
  exact ⟨F.lift x.state, by obtain ⟨a,b,h⟩ := x.capped; exact ⟨a,b,F.caps h⟩, F.emit x.emits⟩

@[simp] theorem state_em (x : Em G Y) : (F.em x).state = F.lift x.state := rfl

@[simp] theorem em_zero (Y) : F.em (0 : Em G Y) = 0 := by ext; simp

@[simp] theorem em_c (Y t) : F.em (Em.c _ Y t) = Em.c _ Y t := by ext; simp

theorem mono : Monotone (F.em (Y := Y)) := fun _ _ h => F.emit h

theorem readLine (p : Piece A B) (t) : F.lift (readLine G p t) = readLine H p t := by
  simp [EN.readLine]

variable {F} {c : ℝ} (h : F.Like c)
include h

theorem Like.rate (A) : rate H A = c * rate G A := by
  rw [rate_eq,rate_eq G,← F.anchor,← F.zero]
  exact h.scale _ _

theorem Like.lon (x : State G A) : lon (F.lift x) = c * lon x := by
  rw [lon_eq, lon_eq x, ← F.anchor]
  simp only [pairing, ← F.zero, h.scale]
  ring

theorem Like.lon_quot (f : Flag Y X Z) (x : State G X.lab) :
    EN.lon (f.quot (F.lift x)) = c * EN.lon (f.quot x) := by
  rw [f.lon_quot, f.lon_quot x,
    entropy_of_dist_sq f.piece f.piece F.lift c h.scale (fun _ _ => F.readLine ..), mul_neg]

theorem Like.lon_ker (f : Flag Y X Z) (x : State G X.lab) :
    EN.lon (f.ker (F.lift x)) = c * EN.lon (f.ker x) := by
  have l := f.lon_grades (F.lift x)
  rw [h.lon, ← f.lon_grades x, h.lon_quot, mul_add] at l
  exact add_left_cancel l

variable [EmCore H]

theorem Like.grade_of_emit (f : Flag Y X Z) (x : Em G X) (a : Em G Y) (q : Em G Z)
    (ha : f.ker x.state = a.state) (hq : f.quot x.state = q.state)
    (ka : Emit X f.i.toMap a.state x.state) (kq : Emit Z f.p.toMap x.state q.state) :
    (F.em x).ker f = F.em a ∧ (F.em x).quot f = F.em q := by
  constructor
  · apply eq_of_le_of_rk_ge ((Em.ker_le _).mpr (F.emit ka))
    simp [Em.rk_eq, h.lon, h.lon_ker, ha]
  · symm
    apply eq_of_le_of_rk_ge ((Em.le_quot _).mpr (F.emit kq))
    simp [Em.rk_eq, h.lon, h.lon_quot, hq]

theorem Like.grade [EmCore G] (f : Flag Y X Z) (x : Em G X) :
    (F.em x).ker f = F.em (x.ker f) ∧ (F.em x).quot f = F.em (x.quot f) :=
  h.grade_of_emit _ _ _ _ rfl rfl (x.ker_emit f) (x.emit_quot f)

end Ferry

structure Bridge (G H : Geo K) where
  up : Ferry G H
  down : Ferry H G
  like : up.Like 1
  retract {A} (x : State G A) : down.lift (up.lift x) = x
  shrinks {A} (x y : State H A) : dist (down.lift x) (down.lift y) ≤ dist x y

namespace Bridge

variable {G H : Geo K} {A : Lab K} {Y : ALab K} (b : Bridge G H)

include b in
theorem rate_eq (A) : rate H A = rate G A := by simpa using b.like.rate A

@[simp] theorem lon_up (x : State G A) : lon (b.up.lift x) = lon x := by simpa using b.like.lon x

@[simp] theorem lon_down (x : State H A) : lon (b.down.lift x) = lon x := by
  let a := lon (b.down.lift x) - lon x
  let d := dist (b.down.lift x) 0 ^ 2 - dist x 0 ^ 2
  have h t : d ≤ 2*t*a := by
    have p := pow_le_pow_left₀ dist_nonneg (b.shrinks x (anchor _ _ t)) 2
    rw [b.down.anchor, dist_anchor_sq, dist_anchor_sq, b.rate_eq] at p
    linarith
  by_contra ne
  have p := h ((d-1)/(2*a))
  have ha : a ≠ 0 := sub_ne_zero.mpr ne
  field_simp at p
  linarith

@[simp] theorem em_down_up (x : Em G Y) : b.down.em (b.up.em x) = x := Em.ext (b.retract _)

end Bridge
end Least

end OAI.NumberTheory.Langlands.BlochKato
