module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Binary
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Reading interval splits in a pair of distinct directions

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
open BSD.P2

@[ext]
structure Compass where
  left : Pole
  right : Pole
  left_nonneg : 0 ≤ left
  right_nonneg : 0 ≤ right
  left_width : left.width = 1
  right_width : right.width = 1
  either_zero : ∀ x, left x = 0 ∨ right x = 0

attribute [simp] Compass.left_width Compass.right_width

namespace Compass

variable (c : Compass)

def flip : Compass := ⟨c.right, c.left, c.right_nonneg, c.left_nonneg,
  c.right_width, c.left_width, fun x => (c.either_zero x).symm⟩
@[simp] theorem flip_left : c.flip.left = c.right := rfl
@[simp] theorem flip_right : c.flip.right = c.left := rfl
@[simp] theorem flip_flip : c.flip.flip = c := rfl

theorem atBase_either {v w : Place ℚ} (h : v ≠ w) (x : Label) :
    Pole.atBase v x = 0 ∨ Pole.atBase w x = 0 := by
  rcases x with x|x
  · by_cases e : x.base = v
    · right; simp [Pole.atBase_inl,e,h]
    · left; simp [Pole.atBase_inl,e]
  · simp

def atBase {v w : Place ℚ} (h : v ≠ w) : Compass :=
  ⟨_, _, Pole.atBase_nonneg v, Pole.atBase_nonneg w, by simp, by simp,
    atBase_either h⟩

def Basic : Prop := ∃ v w, ∃ h : v ≠ w, c = atBase h

/-- Direction used on active axes. -/
def active : Compass :=
  atBase (v := .finite (ratPlace ⟨2, Nat.prime_two⟩)) (w := .infinite ratInf) (by simp)

variable (p : Pole)

def low (t : ℝ) : Pole := p - (p.width * (1-t)) • c.right
def high (t : ℝ) : Pole := p - (p.width * t) • c.left
def arc (I : Arc) : Pole :=
  c.low p I.r - (p.width * I.l) • c.left

theorem arc_eq (I : Arc) :
    c.arc p I = c.high p I.l - (p.width * (1-I.r)) • c.right :=
  sub_right_comm _ _ _

@[simp] theorem low_one : c.low p 1 = p := by simp [low]
@[simp] theorem high_zero : c.high p 0 = p := by simp [high]

@[simp] theorem low_width (t) : (c.low p t).width = p.width * t := by
  simp [low]; ring

@[simp] theorem high_width (t) : (c.high p t).width = p.width * (1-t) := by
  simp [high]; ring

@[simp] theorem arc_width (I) : (c.arc p I).width = p.width * I.length := by
  simp [arc,Arc.length,mul_sub]

@[simp] theorem active_arc (b : ℝ) (I : Arc) :
    active.arc (b • Pole.H) I = I.pole b := by
  simp only [arc,low,Pole.width_smul,Pole.width_H,mul_one]
  change _ - (b * (1-I.r)) • Pole.H - (b * I.l) • dy = _
  unfold Arc.pole
  module

@[simp] theorem arc_top : c.arc p ⊤ = p := by simp [arc]

variable {s t : ℝ}

@[simp] theorem arc_low (h : 0 < t) (k : t ≤ 1) :
    c.arc p (.low h k) = c.low p t := by simp [arc,Arc.low]

@[simp] theorem arc_high (h : 0 ≤ t) (k : t < 1) :
    c.arc p (.high h k) = c.high p t := by simp [arc_eq,Arc.high]

@[simp] theorem flip_low (t) : c.flip.low p t = c.high p (1-t) := rfl

@[simp] theorem flip_high (t) : c.flip.high p t = c.low p (1-t) := by
  simp [high,low]

@[simp] theorem flip_arc (I) : c.flip.arc p I = c.arc p I.rev := by
  rw [arc, arc_eq]
  simp

theorem either_full (s t : ℝ) (x : Label) :
    c.low p t x = p x ∨ c.high p s x = p x := by
  rcases c.either_zero x with h | h
  · right; simp [high,h]
  · left; simp [low,h]

theorem low_diff (s t : ℝ) :
    c.low p t - (p.width * (t-s)) • c.right = c.low p s := by
  unfold low; module

theorem high_diff (s t : ℝ) :
    c.high p t - (p.width * (s-t)) • c.left = c.high p s := by
  unfold high; module

variable {p} (hp : 0 ≤ p.width)
include hp

theorem low_mono : Monotone (c.low p) := fun _ _ h =>
  sub_le_sub_left (smul_le_smul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) hp)
    c.right_nonneg) _

theorem high_anti : Antitone (c.high p) := fun _ _ h =>
  sub_le_sub_left (smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_left h hp)
    c.left_nonneg) _

theorem low_le (ht : t ≤ 1) : c.low p t ≤ p :=
  (c.low_mono hp ht).trans_eq (c.low_one p)

theorem high_le (ht : 0 ≤ t) : c.high p t ≤ p :=
  (c.high_anti hp ht).trans_eq (c.high_zero p)

theorem sup_eq (hs : 0 ≤ s) (ht : t ≤ 1) :
    c.low p t ⊔ c.high p s = p := by
  refine le_antisymm (sup_le (c.low_le hp ht) (c.high_le hp hs)) ?_
  intro x
  rw [Pole.sup_apply]
  rcases c.either_full p s t x with h | h
  · exact le_sup_of_le_left h.ge
  · exact le_sup_of_le_right h.ge

theorem inf_eq (hs : 0 ≤ s) (ht : t ≤ 1) :
    c.low p t ⊓ c.high p s = c.low p t - (p.width * s) • c.left := by
  ext x
  rw [Pole.inf_apply,Pole.sub_apply]
  rcases c.either_full p s t x with h | h
  · rw [h,inf_eq_right.mpr (c.high_le hp hs x)]
    rfl
  · rw [h,inf_eq_left.mpr (c.low_le hp ht x)]
    rw [high,Pole.sub_apply] at h
    rw [sub_eq_self.mp h, sub_zero]

theorem split (hs : 0 ≤ t) (ht : t ≤ 1) :
    Box.UnarySplit p (c.low p t) (c.high p t) where
  sup_eq := c.sup_eq hp hs ht
  zero := by simp [c.inf_eq hp hs ht]

theorem arc_eq_inf (I : Arc) :
    c.arc p I = c.low p I.r ⊓ c.high p I.l :=
  (c.inf_eq hp I.nonneg I.le_one).symm

theorem arc_mono : Monotone (c.arc p) := fun _ _ h => by
  rw [arc_eq_inf _ hp,arc_eq_inf _ hp]
  exact inf_le_inf (c.low_mono hp h.2) (c.high_anti hp h.1)

theorem arc_le (I) : c.arc p I ≤ p :=
  (c.arc_mono hp le_top).trans_eq (c.arc_top p)

end Compass

/-- Interval coordinate frame. The bound p on its axis remains fixed
while increasing on spectator axes. -/
structure Desk where
  i : ℝ
  p : Pole
  pos : 0 < p.width
  c : Compass

namespace Desk

variable (d : Desk)

def flip : Desk := {d with c := d.c.flip}

@[simp] theorem flip_i : d.flip.i = d.i := rfl
@[simp] theorem flip_p : d.flip.p = d.p := rfl
@[simp] theorem flip_c : d.flip.c = d.c.flip := rfl
@[simp] theorem flip_flip : d.flip.flip = d := rfl

variable {b : ℝ} (D : BoxAt b)

def full : BoxAt b := D.update d.i d.p
def low (t : ℝ) : BoxAt b := D.update d.i (d.c.low d.p t)
def high (t : ℝ) : BoxAt b := D.update d.i (d.c.high d.p t)
def arc (I : Arc) : BoxAt b := D.update d.i (d.c.arc d.p I)

@[simp] theorem full_eq : d.full D d.i = d.p := Box.update_self ..
@[simp] theorem low_eq (t) : d.low D t d.i = d.c.low d.p t := Box.update_self ..
@[simp] theorem high_eq (t) : d.high D t d.i = d.c.high d.p t := Box.update_self ..
@[simp] theorem arc_eq (I) : d.arc D I d.i = d.c.arc d.p I := Box.update_self ..

variable {j : ℝ}

@[simp] theorem full_of_ne (h : j ≠ d.i) : d.full D j = D j := Box.update_of_ne _ h _
@[simp] theorem low_of_ne (h : j ≠ d.i) (t) : d.low D t j = D j := Box.update_of_ne _ h _
@[simp] theorem high_of_ne (h : j ≠ d.i) (t) : d.high D t j = D j := Box.update_of_ne _ h _
@[simp] theorem arc_of_ne (h : j ≠ d.i) (I) : d.arc D I j = D j := Box.update_of_ne _ h _

@[simp] theorem flip_full : d.flip.full D = d.full D := rfl
@[simp] theorem flip_low (t) : d.flip.low D t = d.high D (1-t) := rfl
@[simp] theorem flip_high (t) : d.flip.high D t = d.low D (1-t) := by simp [high,low]
@[simp] theorem flip_arc (I) : d.flip.arc D I = d.arc D I.rev := by simp [arc]

@[simp] theorem low_one : d.low D 1 = d.full D := by simp [low,full]
@[simp] theorem high_zero : d.high D 0 = d.full D := by simp [high,full]
@[simp] theorem arc_top : d.arc D ⊤ = d.full D := by simp [arc,full]

variable {t : ℝ}

@[simp] theorem arc_low (h : 0 < t) (k : t ≤ 1) :
    d.arc D (.low h k) = d.low D t := by simp [arc,low]
@[simp] theorem arc_high (h : 0 ≤ t) (k : t < 1) :
    d.arc D (.high h k) = d.high D t := by simp [arc,high]

theorem split (hs : 0 ≤ t) (ht : t ≤ 1) :
    Box.Split d.i (d.full D) (d.low D t) (d.high D t) :=
  (d.c.split d.pos.le hs ht).update D d.i

theorem arc_eq_inf (I) :
    d.arc D I = d.low D I.r ⊓ d.high D I.l :=
  Box.ext fun i => by
    by_cases h : i = d.i
    · simp [h, d.c.arc_eq_inf d.pos.le]
    · simp [h]

theorem low_le (ht : t ≤ 1) : d.low D t ≤ d.full D :=
  Box.update_le_update le_rfl _ (d.c.low_le d.pos.le ht)
theorem high_le (ht : 0 ≤ t) : d.high D t ≤ d.full D :=
  Box.update_le_update le_rfl _ (d.c.high_le d.pos.le ht)
theorem arc_le (I) : d.arc D I ≤ d.full D :=
  Box.update_le_update le_rfl _ (d.c.arc_le d.pos.le I)

theorem arc_le_low (I) (h : I.r ≤ t) : d.arc D I ≤ d.low D t := by
  rw [arc_eq_inf]
  exact inf_le_of_left_le (Box.update_le_update le_rfl _ (d.c.low_mono d.pos.le h))

theorem arc_le_high (I) (h : t ≤ I.l) : d.arc D I ≤ d.high D t := by
  rw [arc_eq_inf]
  exact inf_le_of_right_le (Box.update_le_update le_rfl _ (d.c.high_anti d.pos.le h))

variable {D} {E : BoxAt b} {s : ℝ}

theorem full_self (h : D d.i = d.p) : d.full D = D := by
  rw [full,← h,Box.update_eq_self]

theorem full_mono (h : D ≤ E) : d.full D ≤ d.full E := Box.update_le_update h _ le_rfl

theorem low_mono (h : D ≤ E) (k : s ≤ t) : d.low D s ≤ d.low E t :=
  Box.update_le_update h _ (d.c.low_mono d.pos.le k)

theorem high_mono (h : D ≤ E) (k : t ≤ s) : d.high D s ≤ d.high E t :=
  Box.update_le_update h _ (d.c.high_anti d.pos.le k)

theorem arc_mono (h : D ≤ E) {I K} (k : I ≤ K) : d.arc D I ≤ d.arc E K :=
  Box.update_le_update h _ (d.c.arc_mono d.pos.le k)

end Desk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
