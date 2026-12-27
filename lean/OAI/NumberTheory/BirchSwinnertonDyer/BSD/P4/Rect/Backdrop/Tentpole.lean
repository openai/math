module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Seat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.EyeSupport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Vent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Raw

/-!
# Activation with augmentation

Here we also allow activation *from the empty face*. This requires extra
room: a packing pool of unused axes for the value on the empty face
(and disjointness conditions to be able to use as many axes as desired).
So we do not include such activations in the abstract raw quiver.
An `Awning` packages

* activations (including from the empty face),
* natural retractions for inserting one axis at sufficiently long slab.
  Given a distinguished long subslab on that axis, the retractions work
  uniformly at all slabs containing it and commute with narrowing the
  added axis as long as this containment holds. In particular the
  retraction factors through narrowing to just that subslab.

Retractions can use yet another pool. They need not commute with each
other.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars


namespace Backdrop
open Seat
variable {C : Context} (D : Backdrop C) (Y : Primary) (P : Pool C) {Q : Pool C}

/-- Augmented plate value on a seat; integral version. -/
@[instance_reducible] def seatZ (H : Log.Raw C.R.A) : Seat → Log.Raw C.R.A
  | blank => H
  | placed A => D.cellZ Y A

abbrev seat (H : Log.Raw C.R.A) (a : Seat) : QA C :=
  (payQ C).obj (D.seatZ Y H a)


structure Awning (H : Log.Raw C.R.A) where
  up {a b} : a ≤ b → (D.seat Y H a ⟶ D.seat Y H b)
  undo (Q : Pool C) (i : ℝ) (I : Slab) (a b : Seat) : D.seat Y H b ⟶ D.seat Y H a
  placed_up {A B} (h : A ≤ B) : up (placed_le.mpr h) = D.act Y h
  up_id (a) : up (le_refl a) = 𝟙 _
  up_up {a b c} (h : a ≤ b) (k : b ≤ c) (ok : D.Aloft P c) :
    up h ≫ up k = up (h.trans k)
  up_undo {Q i I a b} (d : Drop i I a b) (ok : D.Span P Q i I b) :
    up d.le ≫ undo Q i I a b = 𝟙 _

  undo_up {Q i I a b a' b'} (d : Drop i I a b) (e : Drop i I a' b')
     (h : a ≤ a') (k : b ≤ b') (ok : D.Span P Q i I b') :
     undo Q i I a b ≫ up h = up k ≫ undo Q i I a' b'
  seat_over {a} (ok : D.Aloft P a) :
    (D.seat Y H a).over (C.inBlockQ (D.podium P a))
  up_over {a b} (h : a ≤ b) (ok : D.Aloft P b) :
    (up h).over (C.inBlockQ (D.podium P b))
  undo_over {Q i I a b} (d : Drop i I a b) (ok : D.Span P Q i I b) :
    (undo Q i I a b).over (C.inBlockQ (D.podium P b ∪ Q.active))


variable {D Y P}

/-- Coefficient map at an augmented plate. -/
@[instance_reducible]
def seatSend (D : Backdrop C) {Z : Primary} {H K} (j : Y ⟶ Z) (x : H ⟶ K) :
    ∀ a, D.seat Y H a ⟶ D.seat Z K a
  | blank => (payQ C).map x
  | placed A => D.send j (.cell A)

namespace Awning
attribute [reassoc] placed_up up_up up_undo undo_up

variable {H : Log.Raw C.R.A} (g : D.Awning Y P H)


/-- Activation from the blank. -/
abbrev point (A : Plate) : (payQ C).obj H ⟶ D.cell Y A :=
  g.up (blank_le (.placed A))

@[reassoc] theorem point_act {A B} (h : A ≤ B) (ok : D.Aloft P (.placed B)) :
    g.point A ≫ D.act Y h = g.point B := by
  rw [← g.placed_up h]
  exact g.up_up _ _ ok

/-- Removing factors through any narrower choice of added slab containing I. -/
@[reassoc] theorem restrict_undo {i I a b c} (d : Drop i I a b) (e : Drop i I a c)
    (k : b ≤ c) (ok : D.Span P Q i I c) :
    g.up k ≫ g.undo Q i I a c = g.undo Q i I a b := by
  rw [← g.undo_up d e le_rfl k ok, g.up_id, Category.comp_id]

end Awning

end Backdrop


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
