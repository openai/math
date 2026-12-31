module

public import OAI.Geometry.PlaneColoring.Book.Gap
public import OAI.Geometry.PlaneColoring.Book.Bar

/-! Realizations of spines: a pair of views linked by an active edge. -/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Book
open Pipes Sound

lemma fits_exists [Sound] {p : Q} (h : p.on) : ∃ o, Fits p o := by
  obtain ⟨r,g,hg,hp⟩ := pivot_exists h
  exact ⟨⟨r,g⟩,h,hg,hp⟩

namespace Spine

lemma g_false (s : Spine) : s.g false = 0 := rfl

variable [Sound]

lemma g_valid {s : Spine} (hs : s.valid) (r : Bool) : (s.g r).valid := by
  cases r
  · rw [g_false]; exact GI.valid_zero
  · rw [(pivot_true hs).2]; simp

lemma g_rev {s : Spine} (hs : s.valid) (r : Bool) : (s.g r).rev = false := by
  cases r
  · rw [g_false]; rfl
  · rw [(pivot_true hs).2]; simp

end Spine

variable {H : Cover}

/-- A physical realization of a spine. Side coordinates on both ends
have the same orientation. -/
structure Edge (s : Score H) where
  sp : Spine
  /-- Physical angle into the edge at side 0. -/
  a : Ang
  v : Bool → View s
  valid : sp.valid
  dest : (v true).x = (v false).x + dir a
  pipe0 : (v false).pipe a = sp.pivot false
  pipe1 : (v true).pipe (a+3) = sp.pivot true
  link : (sp.g true).comp (v true).f = (v false).f

namespace Edge

variable {s : Score H}

def angle (e : Edge s) (r : Bool) : Ang :=
  if r then e.a + 3 else e.a

/-- Spine frame, from physical coordinates. -/
def f (e : Edge s) : GI := (e.v false).f

def ray (e : Edge s) (b : Ang) : Ray :=
  ⟨e.sp, (e.v false).gap e.a b, (e.v false).pipe b, (e.v true).pipe b⟩

lemma angle_not (e : Edge s) (r : Bool) :
    e.angle (!r) = e.angle r + 3 := by
  cases r <;> simp [angle, add_three_add_three]

lemma x_not (e : Edge s) (r : Bool) :
    (e.v (!r)).x = (e.v r).x + dir (e.angle r) := by
  cases r <;> simp [e.dest, angle]

lemma pipe (e : Edge s) (r : Bool) :
    (e.v r).pipe (e.angle r) = e.sp.pivot r := by
  cases r
  · exact e.pipe0
  · exact e.pipe1

lemma q_ray (e : Edge s) (b : Ang) (r : Bool) :
    (e.ray b).q r = (e.v r).pipe b := by
  cases r <;> rfl

variable [Sound]

lemma f_eq (e : Edge s) (r : Bool) :
    e.f = (e.sp.g r).comp (e.v r).f := by
  cases r
  · exact frame_inj (e.v false).valid (valid_comp ..) (by
      rw [frame_comp, Spine.g_false, frame_zero, one_mul]; rfl)
  · exact e.link.symm

lemma frame_eq (e : Edge s) (r : Bool) :
    (e.v r).f.frame = (e.sp.g r).frame⁻¹ * e.f.frame := by
  simp [e.f_eq r]

lemma rev (e : Edge s) (r : Bool) :
    (e.v r).f.rev = e.f.rev := by
  rw [← GI.rev_frame, frame_eq]
  simp [Spine.g_rev e.valid]

lemma gap_ray (e : Edge s) (b : Ang) (r : Bool) :
    (e.ray b).gap r = (e.v r).gap (e.angle r) b := by
  cases r
  · rfl
  have h6 : (e.v false).f.frame.sgn (6 : Gap) = 6 := by
    unfold Frame.sgn; split <;> decide
  change ((e.v false).gap e.a b).opp = (e.v true).gap (e.a+3) b
  rw [(e.v true).gap_of_rev_eq (e.v false) (e.rev true)]
  rw [View.gap, View.gap, gap_three_add, Frame.sgn_add, h6, gapI_add_six]

lemma on (e : Edge s) (r : Bool) :
    ((e.v r).pipe (e.angle r)).on := by
  rw [pipe]; exact on_pivot e.valid _

variable [Census s]

lemma ty (e : Edge s) (r : Bool) :
    (e.v r).ty = e.sp.ty r := by
  rw [← (e.v r).pipe_ty (e.angle r), pipe]
  rfl

lemma through {sp : Spine} (hs : sp.valid) (r : Bool)
    (v : View s) (a : Ang) (h : v.pipe a = sp.pivot r) :
    ∃ e : Edge s, e.sp = sp ∧ e.v r = v ∧ e.angle r = a := by
  have ha : (v.pipe a).on := by rw [h]; exact on_pivot hs _
  cases r
  · let w := v.next a ha
    have hw : w.pipe (a+3) = sp.pivot true := by
      rw [View.next_pipe, h, (pivot_true hs).1]
    have hf : (sp.g true).comp w.f = v.f := by
      apply frame_inj (valid_comp ..) v.valid
      simp [w, h, (pivot_true hs).2]
    exact ⟨⟨sp, a, fun r => if r then w else v, hs, rfl, h, hw, hf⟩, rfl, rfl, rfl⟩
  · have ha' := (v.pipe_on a).mp ha
    let g := (sp.g true).comp v.f
    -- Reverse the linkage, starting from side 1. Orienting the
    -- neighbor in the spine frame makes its reading the first pivot.
    have link :
        (sp.pivot true).decode =
        (sp.pivot false).decode.spin.turn (sp.g true).frame⁻¹ := by
      rw [(pivot_true hs).1, (pivot_true hs).2]
      exact decode_back (on_pivot hs _)
    have spin_invol (p : Pipe) : p.spin.spin = p := by
      rcases p with ⟨_, _, _ | _⟩ <;> rfl
    have decode :
        (s.pipe (v.x + dir a) (a+3)).turn g.frame = (sp.pivot false).decode := by
      unfold g
      rw [← s.spin_pipe ha', frame_comp, Pipe.turn_mul, Pipe.turn_spin,
        ← v.pipe_decode, h, link, ← Pipe.turn_spin, spin_invol, Pipe.turn_turn_inv]
    let w : View s :=
      ⟨v.x + dir a, g, sp.ty false, Census.next_node ha', valid_comp ..,
        congrArg (fun p => p.here.sig) decode⟩
    have hw : w.pipe (a+3) = sp.pivot false :=
      w.pipe_eq _ (valid_on (on_pivot hs _)) decode.symm
    have dest : v.x = w.x + dir (a+3) := by simp [w]
    have h' : v.pipe (a+3+3) = sp.pivot true := by rwa [add_three_add_three]
    exact ⟨⟨sp, a+3, fun r => if r then v else w, hs, dest, hw, h', rfl⟩,
      rfl, rfl, add_three_add_three _⟩

end Edge

def RayActual (s : Score H) (y : Ray) : Prop :=
  ∃ (e : Edge s) (b : Ang), e.ray b = y

def RayCoverage (s : Score H) (P : Ray → Prop) : Prop :=
  ∀ (e : Edge s) (b : Ang), P (e.ray b)

end OAI.Geometry.PlaneColoring.Book
