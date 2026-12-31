module

public import OAI.Geometry.PlaneColoring.Book.Decode
public import OAI.Geometry.PlaneColoring.PipesDefinitions

/-!
# Standardized views

A view of a node records a standardization, i.e., a frame taking its
signature to standard form. Colors/directions can be read in any view;
`delta` relates two views.

* `v.pipe a`: argument is the physical angle.
* `v.read a`: argument is the angle in this view; convenient in sweeps.
-/

public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Book
open Pipes Sound

variable {H : Cover}

structure View (s : Score H) where
  x : ℂ
  f : GI
  ty : Ty
  node : H.Node x
  valid : f.valid
  std : (s.sig x).turn f.frame = ty.sig

/-- Correctness of our basic pipe vocabulary, for a given score. -/
class Census (s : Score H) : Prop where
  has_view {x : ℂ} : H.Node x → ∃ v : View s, v.x = x
  pipe_in (v : View s) (a : Ang) :
    ∃ p : Q, p.valid ∧ p.decode = (s.pipe v.x a).turn v.f.frame
  next_node {x : ℂ} {a : Ang} : s.active x a → H.Node (x + dir a)

namespace View

variable {s : Score H}

/-- Read a pipe at physical angle `a`. -/
def pipe (v : View s) (a : Ang) : Q :=
  Classical.epsilon fun p => p.valid ∧ p.decode = (s.pipe v.x a).turn v.f.frame

@[expose] section

def read (v : View s) (a : Ang) : Q := v.pipe (v.f.frame.sgn a)

/-- Change of frame from v to w. -/
def delta (v w : View s) : GI := w.f.comp v.f.inv

attribute [simp] valid

lemma palette (v : View s) :
    paletteOf v.ty.pal = v.f.frame.pal (H.M v.x) :=
  congrArg Sig.pal v.std.symm

section
variable [Census s] (v : View s) (a : Ang)

lemma pipe_valid : (v.pipe a).valid :=
  (Classical.epsilon_spec (Census.pipe_in v a)).1

lemma pipe_decode : (v.pipe a).decode = (s.pipe v.x a).turn v.f.frame :=
  (Classical.epsilon_spec (Census.pipe_in v a)).2

lemma pipe_on : (v.pipe a).on ↔ s.active v.x a := by
  rw [← Q.decode_on, pipe_decode, Pipe.turn_on, Score.pipe_on]

lemma read_valid : (v.read a).valid :=
  v.pipe_valid _

attribute [simp] pipe_valid read_valid

end

section
variable [Sound] (v w : View s)

@[simp]
lemma valid_delta : (v.delta w).valid := valid_comp _ _

lemma frame_delta :
    (v.delta w).frame = w.f.frame * v.f.frame⁻¹ := by
  simp [delta]

lemma sig_delta (h : v.x = w.x) :
    v.ty.sig.turn (v.delta w).frame = w.ty.sig := by
  rw [← v.std, frame_delta, Sig.turn_mul, Sig.turn_inv_turn, h, w.std]

lemma ty_eq (h : v.x = w.x) : v.ty = w.ty :=
  sig_turn_inj (sig_delta v w h)

lemma stab_delta (h : v.x = w.x) : (v.delta w).stab v.ty :=
  stab_iff.mpr ⟨v.valid_delta w, by rw [sig_delta v w h, ty_eq v w h]⟩

lemma ext (h : v.x = w.x) (hf : v.f = w.f) : v = w := by
  have ht := v.ty_eq w h
  cases v; cases w; congr

def turn (g : GI) (hg : g.stab v.ty) : View s where
  x := v.x
  f := g.comp v.f
  ty := v.ty
  node := v.node
  valid := valid_comp _ _
  std := by
    rw [frame_comp, Sig.turn_mul, v.std]
    exact (stab_iff.mp hg).2

@[simp] lemma x_turn (g : GI) (hg) : (v.turn g hg).x = v.x := rfl
@[simp] lemma f_turn (g : GI) (hg) : (v.turn g hg).f = g.comp v.f := rfl
@[simp] lemma ty_turn (g : GI) (hg) : (v.turn g hg).ty = v.ty := rfl

@[simp]
lemma delta_turn (g : GI) (hg) : v.delta (v.turn g hg) = g :=
  frame_inj (valid_delta ..) (stab_iff.mp hg).1 (by simp [frame_delta])

lemma turn_delta (h : v.x = w.x) : v.turn (v.delta w) (v.stab_delta w h) = w := by
  apply View.ext
  · exact h
  rw [f_turn]
  exact frame_inj (valid_comp ..) w.valid (by simp [frame_delta])

end

variable [Sound] [Census s]

lemma pipe_eq (v : View s) (a : Ang) {p : Q} (hp : p.valid)
    (hd : p.decode = (s.pipe v.x a).turn v.f.frame) :
    v.pipe a = p :=
  decode_inj (pipe_valid ..) hp (by rw [pipe_decode, hd])

@[simp]
lemma pipe_ty (v : View s) (a : Ang) : (v.pipe a).ty = v.ty := by
  have he : (v.pipe a).ty.sig = (s.sig v.x).turn v.f.frame :=
    congrArg (fun p => p.here.sig) (v.pipe_decode a)
  apply sig_turn_inj (f := 1)
  rw [Sig.turn_one, he, v.std]

@[simp]
lemma read_ty (v : View s) (a : Ang) : (v.read a).ty = v.ty := v.pipe_ty _

lemma pipe_turn (v : View s) (g : GI) (hg) (a : Ang) :
    (v.turn g hg).pipe a = g.q (v.pipe a) := by
  have hs : g.stab (v.pipe a).ty := by rw [pipe_ty]; exact hg
  apply pipe_eq _ _ (valid_q (pipe_valid ..) hs)
  rw [decode_q (pipe_valid ..) hs, pipe_decode, f_turn, x_turn, frame_comp, Pipe.turn_mul]

lemma read_turn (v : View s) (g : GI) (hg) (a : Ang) :
    (v.turn g hg).read (g.frame.sgn a) = g.q (v.read a) := by
  have h : (g.frame * v.f.frame).sgn (g.frame.sgn a) = v.f.frame.sgn a := by
    rw [Frame.sgn_mul]
    cases hg' : g.frame.rev <;> cases hv : v.f.frame.rev <;>
      simp only [Frame.sgn, hg', hv] <;> simp
  rw [read, pipe_turn, f_turn, frame_comp, h, read]

lemma pipe_delta (v w : View s) (h : v.x = w.x) (a : Ang) :
    (v.delta w).q (v.pipe a) = w.pipe a := by
  rw [← v.pipe_turn _ (v.stab_delta w h), turn_delta _ _ h]

lemma read_delta (v w : View s) (h : v.x = w.x) (a : Ang) :
    (v.delta w).q (v.read a) = w.read ((v.delta w).frame.sgn a) := by
  rw [← v.read_turn _ (v.stab_delta w h), turn_delta _ _ h]

lemma back_decode (v : View s) (a : Ang) (ha : (v.pipe a).on) :
    (v.pipe a).back.decode =
      (s.pipe (v.x + dir a) (a + 3)).turn ((v.pipe a).g.inv.comp v.f).frame := by
  rw [decode_back ha, pipe_decode, ← Pipe.turn_spin,
      s.spin_pipe ((v.pipe_on _).mp ha), frame_comp, frame_inv, Pipe.turn_mul]

/-- Canonical neighboring view, along physical angle `a`. -/
def next (v : View s) (a : Ang) (ha : (v.pipe a).on) : View s where
  x := v.x + dir a
  f := (v.pipe a).g.inv.comp v.f
  ty := (v.pipe a).back.ty
  node := Census.next_node ((v.pipe_on _).mp ha)
  valid := valid_comp ..
  std := congrArg (fun p => p.here.sig) (v.back_decode a ha).symm

@[simp] lemma x_next (v : View s) (a : Ang) (ha) :
    (v.next a ha).x = v.x + dir a := rfl
@[simp] lemma f_next (v : View s) (a : Ang) (ha) :
    (v.next a ha).f = (v.pipe a).g.inv.comp v.f := rfl
@[simp] lemma ty_next (v : View s) (a : Ang) (ha) :
    (v.next a ha).ty = (v.pipe a).back.ty := rfl

lemma next_pipe (v : View s) (a : Ang) (ha) :
    (v.next a ha).pipe (a + 3) = (v.pipe a).back :=
  pipe_eq _ _ (valid_on (on_back ha)) (v.back_decode a ha)

lemma rev_next (v : View s) (a : Ang) (ha) :
    (v.next a ha).f.rev = v.f.rev := by
  change (v.next a ha).f.frame.rev = _
  rw [f_next, frame_comp, frame_inv]
  simp

end
end View
end OAI.Geometry.PlaneColoring.Book
