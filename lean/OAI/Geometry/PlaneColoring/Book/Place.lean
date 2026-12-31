module

public import OAI.Geometry.PlaneColoring.Book.Gap

/-!
# Square occurrences and coverage

A square record `sq` matches a physical placement if the gap is correct
and all reached corners faithfully report both pipes, reaching their
neighbor along either active pipe. We don't require connectedness of
the reached set.

Coverage says that every two angles at any node can be seen as the two
directions (in either order) at some reached corner of some matching
square in our table. It therefore tolerates frame changes, axis swaps
and rerooting.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Book
open Pipes Sound

/-- Geometric placement of a (possibly degenerate) unit rhombus,
with frame taking physical coordinates to common square coordinates. -/
structure Place where
  x : ℂ
  a : Ang
  b : Ang
  f : GI

namespace Place

def pos (z : Place) (i : Ix) : ℂ :=
  z.x + (if ixBit i false then dir z.a else 0) +
    (if ixBit i true then dir z.b else 0)

def dir (z : Place) (i : Ix) (j : Bool) : Ang :=
  let t := if j then z.b else z.a
  if ixBit i j then t + 3 else t

def gap (z : Place) : GapI :=
  gapI (z.f.frame.sgn (Pipes.gap z.a z.b))

end Place

variable {H : Cover}

/-- All reached corners are genuine, and reach is closed along
active edges. -/
structure Match (s : Score H) (z : Place) (sq : Square) : Prop where
  valid : z.f.valid
  gap : sq.d = z.gap
  corner (i : Ix) (h : (sq.corner i).reached) :
    (sq.corner i).g.valid ∧
    (sq.corner i).g.rev = false ∧
    ∃ v : View s,
      v.x = z.pos i ∧ v.f = (sq.corner i).g.inv.comp z.f ∧
      ∀ j, v.pipe (z.dir i j) = (sq.corner i).pipe j
  reach {i : Ix} {j : Bool} :
    (sq.corner i).reached → ((sq.corner i).pipe j).on →
    (sq.corner (otherIx i j)).reached

/-- Every node and two angles are realized by some matching placement. -/
def Coverage (s : Score H) (P : Square → Prop) : Prop :=
  ∀ x, H.Node x → ∀ a b : Ang,
  ∃ sq, P sq ∧ ∃ z i j,
    Match s z sq ∧ (sq.corner i).reached ∧
    z.pos i = x ∧ z.dir i j = a ∧ z.dir i (!j) = b

lemma ixBit_otherIx (i : Ix) (j k : Bool) :
    ixBit (otherIx i j) k = if k = j then !(ixBit i k) else ixBit i k := by
  revert i j k; decide

@[simp]
lemma otherIx_otherIx (i : Ix) (j : Bool) : otherIx (otherIx i j) j = i := by
  revert i j; decide

namespace Place

lemma pos_other (z : Place) (i : Ix) (j : Bool) :
    z.pos (otherIx i j) = z.pos i + Pipes.dir (z.dir i j) := by
  cases j <;> cases hx : ixBit i false <;> cases hy : ixBit i true <;>
    simp [pos, dir, ixBit_otherIx, hx, hy] <;> abel

lemma dir_other (z : Place) (i : Ix) (j : Bool) :
    z.dir (otherIx i j) j = z.dir i j + 3 := by
  simp only [dir, ixBit_otherIx, ↓reduceIte]
  cases ixBit i j <;> simp [add_three_add_three]

lemma dir_parallel (z : Place) (i : Ix) (j : Bool) :
    z.dir (otherIx i j) (!j) = z.dir i (!j) := by
  simp [dir, ixBit_otherIx]

end Place

namespace Match

variable {s : Score H} {z : Place} {sq : Square}
variable (m : Match s z sq) (i : Ix) (hi : (sq.corner i).reached)

/-- Corner view used in the square. -/
def view : View s := (m.corner i hi).2.2.choose

lemma x : (m.view i hi).x = z.pos i :=
  (m.corner i hi).2.2.choose_spec.1

lemma f : (m.view i hi).f = (sq.corner i).g.inv.comp z.f :=
  (m.corner i hi).2.2.choose_spec.2.1

lemma pipe (j : Bool) :
    (m.view i hi).pipe (z.dir i j) = (sq.corner i).pipe j :=
  (m.corner i hi).2.2.choose_spec.2.2 j

include m in
lemma gap_corner :
    sq.gap i = gapI (z.f.frame.sgn (Pipes.gap (z.dir i false) (z.dir i true))) := by
  have ht : ((i == 0) || (i == 3)) = ((ixBit i false) == (ixBit i true)) := by
    clear m
    revert i; decide
  have h6 : z.f.frame.sgn (6 : Gap) = 6 := by
    unfold Frame.sgn; split <;> decide
  rw [Square.gap, ht, m.gap, Place.gap]
  unfold Place.dir
  cases ixBit i false <;> cases ixBit i true <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  · rfl
  · rw [Pipes.gap_add_three, Frame.sgn_add, h6, gapI_add_six]; rfl
  · rw [Pipes.gap_three_add, Frame.sgn_add, h6, gapI_add_six]; rfl
  · rw [Pipes.gap_add_add]
    rfl

variable [Sound]

lemma rev : (m.view i hi).f.rev = z.f.rev := by
  rw [f]
  rw [← GI.rev_frame, frame_comp, frame_inv]
  simp [(m.corner i hi).2.1]

lemma gap_view :
    (m.view i hi).gap (z.dir i false) (z.dir i true) = sq.gap i := by
  rw [m.gap_corner, View.gap]
  unfold Frame.sgn
  have h := m.rev i hi
  change (m.view i hi).f.frame.rev = z.f.frame.rev at h
  rw [h]

lemma pair :
    (m.view i hi).pair (z.dir i false) (z.dir i true) = sq.pair i := by
  rw [View.pair, pipe, pipe, gap_view]
  rfl

lemma ty [Census s] : (m.view i hi).ty = (sq.corner i).ty := by
  rw [← (m.view i hi).pipe_ty (z.dir i false), pipe]; rfl

end Match

lemma Coverage.mono_actual {s : Score H} {P Q : Square → Prop}
    (h : Coverage s P)
    (step : ∀ sq, P sq → ∀ z, Match s z sq → Q sq) :
    Coverage s Q := by
  intro x hx a b
  obtain ⟨sq,hp,z,i,j,m,h⟩ := h x hx a b
  exact ⟨sq,step sq hp z m,z,i,j,m,h⟩

end OAI.Geometry.PlaneColoring.Book
