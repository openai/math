module

public import OAI.Geometry.PlaneColoring.Book.Edge
public import OAI.Geometry.PlaneColoring.Book.Place

/-!
# Bar correspondence

Given an actual square and a reached corner, fitting orientations of a
pipe correspond to ways to view that edge on a spine (none for a quiet pipe).
This file proves existence in both directions and relates both endpoints'
frames. In particular, the ray along the other axis reads from the record as
`Square.bar`.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Book
open Pipes Sound

variable {H : Cover} {s : Score H}

structure Edge.At (e : Edge s) (z : Place) (i : Ix) (j r : Bool) : Prop where
  x : (e.v r).x = z.pos i
  angle : e.angle r = z.dir i j

structure BarMatch {z : Place} {sq : Square} (m : Match s z sq)
    (e : Edge s) (i : Ix) (j : Bool) (o : Orient) : Prop
    extends e.At z i j o.r where
  reached : (sq.corner i).reached
  delta : (m.view i reached).delta (e.v o.r) = o.g

variable {z : Place} {sq : Square} {m : Match s z sq}
variable {e : Edge s} {i : Ix} {j : Bool} {o : Orient}

lemma Edge.At.other {r : Bool} (h : e.At z i j r) :
    e.At z (otherIx i j) j (!r) where
  x := by rw [Edge.x_not, h.x, h.angle, Place.pos_other]
  angle := by rw [Edge.angle_not, h.angle, Place.dir_other]

lemma Edge.At.bar {r : Bool} (h : e.At z i j r) (m : Match s z sq)
    (hi : (sq.corner i).reached) :
    ∃ o, o.r = r ∧ BarMatch m e i j o :=
  ⟨⟨r, (m.view i hi).delta (e.v r)⟩, rfl, h, hi, rfl⟩

namespace BarMatch
variable (h : BarMatch m e i j o)

lemma view_x : (m.view i h.reached).x = (e.v o.r).x := by
  rw [Match.x, h.x]

variable [Sound] [Census s]
include h

lemma on : ((sq.corner i).pipe j).on := by
  rw [← m.pipe i h.reached, View.pipe_on, h.view_x, ← h.angle, ← View.pipe_on]
  exact e.on _

lemma stab : o.g.stab ((sq.corner i).pipe j).ty := by
  rw [← m.pipe i h.reached, View.pipe_ty, ← h.delta]
  exact View.stab_delta _ _ h.view_x

lemma pivot : o.g.q ((sq.corner i).pipe j) = e.sp.pivot o.r := by
  rw [← h.delta, ← m.pipe i h.reached, View.pipe_delta _ _ h.view_x, ← h.angle, e.pipe]

lemma sp : sq.barSp i j = e.sp := by
  unfold Square.barSp
  rw [← sp_q h.on h.stab, h.pivot, sp_pivot e.valid]

lemma fits : Fits ((sq.corner i).pipe j) o := by
  refine ⟨h.on, h.stab, ?_⟩
  rw [h.pivot, ← h.sp]; rfl

lemma reached_other : (sq.corner (otherIx i j)).reached :=
  m.reach h.reached h.on

lemma barG : sq.barG i j o = e.f.comp z.f.inv := by
  unfold Square.barG
  apply frame_inj (valid_comp ..) (valid_comp ..)
  simp only [frame_comp, frame_inv, h.sp, ← h.delta, View.frame_delta, m.f, e.frame_eq]
  group

lemma other : BarMatch m e (otherIx i j) j (sq.barFar i j o) := by
  refine ⟨h.toAt.other, h.reached_other, ?_⟩
  unfold Square.barFar
  apply frame_inj (View.valid_delta ..) (valid_comp ..)
  simp only [View.frame_delta, frame_comp, frame_inv, m.f, h.sp, h.barG, e.frame_eq]
  group

lemma barQ :
    sq.barQ i j o = (e.v o.r).pipe (z.dir i (!j)) := by
  rw [Square.barQ, ← h.delta, ← m.pipe i h.reached, View.pipe_delta _ _ h.view_x]

omit [Census s] in
lemma gap :
    o.g.gap (sq.barGap i j) = (e.v o.r).gap (e.angle o.r) (z.dir i (!j)) := by
  have he : sq.barGap i j =
      (m.view i h.reached).gap (z.dir i j) (z.dir i (!j)) := by
    cases j
    · exact (m.gap_view i h.reached).symm
    · rw [View.gap_swap]
      change (sq.gap i).flip = ((m.view i h.reached).gap (z.dir i false) _).flip
      rw [Match.gap_view]
  rw [← h.delta, he, View.gap_delta, h.angle]

lemma ray : sq.bar i j o = e.ray (z.dir i (!j)) := by
  simp only [Square.bar, h.sp, h.barQ, h.other.barQ, Place.dir_parallel, h.gap,
    ← Edge.gap_ray]
  have hr : (sq.barFar i j o).r = !o.r := rfl
  rw [hr]
  have hd : (e.ray (z.dir i (!j))).d.valid := View.valid_gap ..
  have ho : ∀ d : GapI, d.valid → d.opp.opp = d := by decide
  cases o.r
  · rfl
  · simp only [Ray.gap, ↓reduceIte, ho _ hd]
    rfl

end BarMatch

lemma Match.bar [Sound] [Census s] (m : Match s z sq)
    (hi : (sq.corner i).reached) (h : Fits ((sq.corner i).pipe j) o) :
    ∃ e, BarMatch m e i j o := by
  rw [← m.pipe i hi] at h
  have hs : o.g.stab (m.view i hi).ty := by simpa using h.2.1
  let w := (m.view i hi).turn o.g hs
  have hp : w.pipe (z.dir i j) = (sq.barSp i j).pivot o.r := by
    rw [View.pipe_turn, h.2.2, m.pipe]
    rfl
  obtain ⟨e, _, hv, ha⟩ := Edge.through (valid_sp _) _ _ _ hp
  exact ⟨e, ⟨by rw [hv]; exact m.x i hi, ha⟩,
    hi, by rw [hv]; exact View.delta_turn ..⟩

lemma Coverage.bar {P : Square → Prop} (cov : Coverage s P)
    (e : Edge s) (r : Bool) (b : Ang) :
    ∃ sq, P sq ∧ ∃ z, ∃ m : Match s z sq, ∃ i j o,
      o.r = r ∧ BarMatch m e i j o ∧ z.dir i (!j) = b := by
  obtain ⟨sq,hp,z,i,j,m,hi,hx,ha,hb⟩ := cov _ (e.v r).node (e.angle r) b
  have at_corner : e.At z i j r := ⟨hx.symm,ha.symm⟩
  obtain ⟨o,hr,ho⟩ := at_corner.bar m hi
  exact ⟨sq,hp,z,m,i,j,o,hr,ho,hb⟩

/-- If witnessing the ray from either endpoint suffices, the edge can be
orientated along the square axis. -/
lemma Coverage.bar_half [Sound] [Census s]
    {P : Square → Prop} (cov : Coverage s P) (e : Edge s) (b : Ang) :
    ∃ sq, P sq ∧ ∃ z, ∃ m : Match s z sq, ∃ i j o,
      ixBit i j = false ∧ BarMatch m e i j o ∧ z.dir i (!j) = b := by
  obtain ⟨sq,hp,z,m,i,j,o,_,h,hb⟩ := cov.bar e false b
  cases hi : ixBit i j with
  | false => exact ⟨sq,hp,z,m,i,j,o,hi,h,hb⟩
  | true =>
    refine ⟨sq,hp,z,m,otherIx i j,j,_,?_,h.other,?_⟩
    · simp [ixBit_otherIx, hi]
    · rw [Place.dir_parallel, hb]

end OAI.Geometry.PlaneColoring.Book
