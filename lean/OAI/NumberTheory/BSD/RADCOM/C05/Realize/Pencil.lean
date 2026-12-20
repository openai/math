module
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Triple
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Cross

/-!
# Pencils

`Drum`: pair of walls with labels 0 and 1.
At a location `l` the two walls give a triple test on all carriers.
But also each leg is realized by a matrix on combined axes
(if all the widths involved have support there).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize

open Post Sheet OAI.NumberTheory.HeckeWeil.AR

variable {T : Tower} {C : Sheet} {W : World T C} {s t : Finset ℕ}
  {P : Patch W} {l : Loc} {B : HMat ℕ} {c : Carrier C} {u : Ev C.Cut}

def Loc.jump (l : Loc) (B : HMat ℕ) : Loc := ⟨l.t,l.face,B+l.A⟩

lemma Loc.Valid.jump (h : l.Valid W s) (b : W.Valid l.t B) :
    (l.jump B).Valid W s :=
  World.On.withWidth h (b.add h.valid)

structure Drum where
  v : QRow ℕ
  a : ℝ

namespace Drum

def p (d : Drum) : Wall ℤ := ⟨d.v,0,d.a⟩
def q (d : Drum) : Wall ℤ := ⟨d.v,1,d.a⟩
def w (d : Drum) : HMat ℕ := d.p.wt

lemma w_eq (d : Drum) : d.w = d.a • d.v.sq := rfl
lemma pw (d : Drum) : d.p.wt = d.w := rfl
lemma qw (d : Drum) : d.q.wt = d.w := rfl

lemma alt (d : Drum) : d.p.Alt d.q := ⟨rfl,zero_ne_one⟩

structure Valid (k : Kinds) (t : Finset ℕ) (d : Drum) : Prop where
  ray : k.RayOn t d.v
  nonneg : 0 ≤ d.a

namespace Valid

variable {k : Kinds} {d : Drum}

lemma p (h : d.Valid k t) : (k.dom t true).Step d.p := ⟨h.ray, trivial, h.nonneg⟩
lemma q (h : d.Valid k t) : (k.dom t true).Step d.q := ⟨h.ray, trivial, h.nonneg⟩
lemma w (h : d.Valid k t) : k.Valid t true d.w := by
  rw [← pw]; exact Kinds.valid_wt h.p

lemma mono (h : d.Valid k s) (st : s ⊆ t) : d.Valid k t :=
  ⟨h.ray.mono st,h.nonneg⟩

end Valid
end Drum

variable [C.Tensor]

def wall (W : World T C) (p : Wall ℤ) (c : Carrier C) : Ev C.Arr :=
  fun t F A => (c.grid W t).d F p A

def Loc.wall (W : World T C) (l : Loc) (p : Wall ℤ) (c : Carrier C) : C.Arr :=
  l.read (Realize.wall W p c)

def Drum.pencil (W : World T C) (d : Drum) (l : Loc) : Triple W :=
  let m := l.jump d.w
  .fork W l m m (m.jump d.w) (l.wall W d.p) (l.wall W d.q) (m.wall W d.q) (m.wall W d.p)

variable {d : Drum} {p : Wall ℤ}

section
variable [T.BasicLaws] [C.Length] [C.Linear KB] [C.Compatible KB] [C.Biexact]
  [hW : W.Good]
include hW

omit [T.BasicLaws] [C.Compatible KB] [C.Biexact] in
lemma Loc.Valid.flow (h : l.Valid W s) (hp : W.Step l.t p) (e : p.wt = B) :
    l.Flow W s (l.wall W p) (l.jump B) := by
  subst B
  refine ⟨h, h.jump (Kinds.valid_wt hp), ?_, ?_⟩
  · intro c hc
    have m := hc.d_on h hp
    rw [add_comm] at m
    exact m
  · intro c d f hf
    have m := hf.comm_d h hp
    rw [add_comm] at m
    exact m

lemma Drum.Valid.pencil (v : d.Valid W.k l.t) (h : l.Valid W s) :
    (d.pencil W l).Valid s := by
  have j := h.jump v.w
  refine Triple.valid_fork (h.flow v.p d.pw) (h.flow v.q d.qw)
    (j.flow v.q d.qw) (j.flow v.p d.pw) ?_
  intro c hc
  have m := (hc.regular h.axes).lex h.face h.valid v.p v.q d.alt
  rw [d.pw, d.qw, add_comm] at m
  exact m

end

def doubled (W : World T C) (c : Carrier C) (u : Ev C.Cut) : Ev C.Cut :=
  fun t F A => (c.X W t F A).box (c.X W t F A) (u t F A) (u t F A)

lemma doubled_shift : doubled W (c.shift B) (u.shift B) = (doubled W c u).shift B := by
  unfold doubled; rw [Carrier.X_shift]; rfl

namespace Patch

def dup (P : Patch W) : Patch W :=
  ⟨P.c ⊞ P.c, doubled W P.c P.lo, doubled W P.c P.hi⟩

lemma shift_dup : (P.shift B).dup = P.dup.shift B := by
  simp only [dup, shift, Carrier.plus_shift, doubled_shift]

lemma dup_term : (term W c u).dup = term W (c ⊞ c) (doubled W c u) := by
  have h : doubled W c ⊥ = ⊥ := funext fun _ => funext fun _ => funext fun _ => Ob.box_bot_bot ..
  simp only [dup, term, h]

lemma seg_dup : P.dup.seg (.single l) = P.seg (.pair l l) := rfl

lemma seg_shift : (P.shift B).seg (.single l) = P.seg (.single (l.jump B)) := rfl

lemma seg_dup_shift : (P.shift B).dup.seg (.single l) = P.seg (.pair (l.jump B) (l.jump B)) := by
  rw [shift_dup, seg_shift, seg_dup]

omit [C.Tensor] in
lemma shift_shift (P : Patch W) (B D) : (P.shift B).shift D = P.shift (B + D) := by
  simp only [shift, Carrier.shift_shift, Ev.shift_shift]

lemma map_at {Q : Patch W} {f}
    (p : P.Valid s) (q : Q.Valid s) (m : Mat W s P.c Q.c f)
    (h : ∀ ⦃l : Loc⦄, l.Valid W s →
      (P.seg (.single l)).Map (l.read f) (Q.seg (.single l))) : P.Map s f Q :=
  ⟨p,q,m,fun k => (h (l := ⟨_,_,_⟩) k).low, fun k => (h (l := ⟨_,_,_⟩) k).high⟩

lemma Valid.dup [C.Linear KB] [C.Length] [hW : W.Good] (h : P.Valid s) : P.dup.Valid s :=
  ⟨h.lower.box h.lower, h.upper.box h.upper, fun k => Ob.box_mono _ _ (h.le k) (h.le k)⟩

end Patch

namespace Drum

def α (W : World T C) (d : Drum) (c : Carrier C) : Ev C.Arr :=
  fun t F A => (d.pencil W ⟨t,F,A⟩).f c

def β (W : World T C) (d : Drum) (c : Carrier C) : Ev C.Arr :=
  fun t F A => (d.pencil W ⟨t,F,A⟩).g c

def pinhole (d : Drum) (P : Patch W) : Patch W :=
  P.ker (d.α W P.c) (P.shift d.w).dup

def center (d : Drum) (P : Patch W) : Patch W :=
  (P.shift d.w).dup.ker (d.β W P.c) ((P.shift d.w).shift d.w)

variable [C.Length]

lemma singleton_ker (P Q : Patch W) (f : Ev C.Arr) :
    (P.ker f Q).wt (.single l) = (P.seg (.single l)).h (l.read f) (Q.seg (.single l)) := rfl

lemma pinhole_wt :
    (d.pinhole P).wt (.single l) = P.h (d.pencil W l).fst := by
  rw [pinhole, singleton_ker, Patch.seg_dup_shift]; rfl

lemma center_wt :
    (d.center P).wt (.single l) = P.h (d.pencil W l).snd := by
  rw [center, singleton_ker, Patch.seg_dup_shift, Patch.seg_shift, Patch.seg_shift]; rfl

variable [T.BasicLaws] [C.Linear KB] [C.Compatible KB] [C.Biexact] [hW : W.Good]
include hW

lemma Valid.map_α (v : d.Valid W.k s) (h : P.Valid s) :
    P.Map s (d.α W P.c) (P.shift d.w).dup := by
  apply Patch.map_at h (h.shift v.w).dup
  · have hp := Mat.wall h.car v.p
    have hq := Mat.wall h.car v.q
    rw [d.pw] at hp
    rw [d.qw] at hq
    exact hp.pair hq
  intro l k
  rw [Patch.seg_dup_shift]
  exact h.seg ((v.mono k.axes.sub).pencil k).fst

lemma Valid.map_β (v : d.Valid W.k s) (h : P.Valid s) :
    (P.shift d.w).dup.Map s (d.β W P.c) ((P.shift d.w).shift d.w) := by
  apply Patch.map_at (h.shift v.w).dup ((h.shift v.w).shift v.w)
  · have hp := Mat.wall_shift h.car v.p v.w
    have hq := Mat.wall_shift h.car v.q v.w
    rw [d.pw] at hp
    rw [d.qw] at hq
    rw [Patch.shift_shift]
    exact hq.neg.copair hp
  intro l k
  rw [Patch.seg_dup_shift, Patch.seg_shift, Patch.seg_shift]
  exact h.seg ((v.mono k.axes.sub).pencil k).snd

lemma Valid.pinhole (v : d.Valid W.k s) (h : P.Valid s) :
    (d.pinhole P).Valid s := (v.map_α h).ker_valid

lemma Valid.center (v : d.Valid W.k s) (h : P.Valid s) :
    (d.center P).Valid s := (v.map_β h).ker_valid

end Drum

/-- Freeze a face. -/
def Patch.glass (P : Patch W) (F : Face) : Patch W :=
  ⟨P.c.freeze F 0, P.lo.freeze F 0, P.hi.freeze F 0⟩

open scoped Classical

def Loc.withFace (l : Loc) (F : Face) : Loc := { l with face := F ∪ l.face }

namespace Patch

variable {F : Face}

lemma Valid.glass (h : P.Valid s) (k : W.Test s t F 0) :
    (P.glass F).Valid t :=
  ⟨h.lower.freeze k, h.upper.freeze k, fun m => h.le (k.trans m)⟩

lemma seg_glass : (P.glass F).seg (.single l) = P.seg (.single (l.withFace F)) := by
  simp [glass, seg, Shot.cut, Loc.read, Loc.withFace]

lemma seg_glass_pair :
    (P.glass F).seg (.pair l l) = P.seg (.pair (l.withFace F) (l.withFace F)) := by
  simp [glass, seg, Shot.cut, Loc.read, Loc.withFace, Carrier.X_freeze]

lemma wt_glass [C.Length] :
    (P.glass F).wt (.single l) = P.wt (.single (l.withFace F)) := by
  rw [wt, seg_glass, wt]

lemma spin_glass [C.Length] :
    (P.glass F).h (d.pencil W l).snd =
      P.h (d.pencil W (l.withFace F)).snd := by
  dsimp only [h, Drum.pencil, Triple.snd, Triple.fork]
  rw [seg_glass, seg_glass_pair]
  simp [glass, Loc.jump, Loc.withFace, Loc.wall, wall, Loc.read, Carrier.grid_freeze]

end Patch

namespace Patch

/-- A reduction template, universally in future pencil.

The donor is a term satisfying condition `R`.
The error patch is the left kernel of the pencil
on a *fixed* patch. The tail is the forward translate
of a *fixed* patch. -/
def Reduction (s : Finset ℕ) (P : Patch W)
    [C.Length] (R : Finset ℕ → Carrier C → Ev C.Cut → Prop) : Prop :=
  ∃ X Y : Patch W, X.Valid s ∧ Y.Valid s ∧
    ∀ ⦃t⦄, W.Above s t → ∀ ⦃d : Drum⦄, d.Valid W.k t →
      ∃ a z, R t a z ∧ P.Transfer t (term W a z) (d.pinhole X) (Y.shift d.w)

variable [T.BasicLaws] [C.Length] [C.Linear KB] [C.Compatible KB] [C.Biexact]
  [hW : W.Good]
include hW

lemma reduce_interval (h : P.Valid s) : P.Reduction s (Term W) := by
  refine ⟨P, _, h, (term_valid h.lower).dup, ?_⟩
  intro t st d v
  obtain ⟨z,hz,r⟩ := (v.map_α (h.mono st)).transfer_interval
  rw [← shift_dup, shift_term, dup_term]
  exact ⟨_,z,hz,r⟩

lemma reduce_term (h : Term W s c u) : (term W c u).Reduction s (Kernel W) := by
  obtain ⟨b,q,f,g,hf,hg,e⟩ := h
  let X : Patch W := ⟨q, fun t F A => (g t F A).im, q.full W⟩
  have x : X.Valid s := ⟨hg.im, .full hg.tgt, hg.im.le⟩
  refine ⟨X, _, x, (term_valid hg.ker).dup, ?_⟩
  intro t st d v
  have j := (hg.mono st).shift v.w
  rw [← shift_dup, shift_term, dup_term]
  apply (v.map_α (x.mono st)).transfer_term rfl (hf.mono st) (j.plus j)
  · intro r F A k
    rw [Arr.im_plus, (j.on k).tgt]
    rfl
  · exact fun _ _ _ k => e (k.weaken st.sub)
  · intro r F A k
    rw [Arr.ker_plus, (j.on k).src]
    rfl

end Patch
end OAI.NumberTheory.BSD.RADCOM.C05.Realize
