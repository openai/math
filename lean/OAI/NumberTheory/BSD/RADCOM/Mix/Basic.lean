module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Defs
public import OAI.NumberTheory.BSD.RADCOM.HMat.Mask

/-!
# Mixed width increments and posts

`b.Fits Q d` is for literal multipliers at **target** width Q,
increment d. We write `M.mult b Q d m` for the action.

A post pairs one quartet of auxiliary axes with one fresh marker.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet

variable {a : ℕ}

namespace Frame

structure Fits (b : Frame a) (Q d : HMat ℕ) : Prop where
  ok : b.OK Q
  sub : b.OK (Q-d)
  «on» : d.On b.mark

variable {b : Frame a} {Q d : HMat ℕ}

lemma Fits.valid (h : b.Fits Q d) : b.Valid := h.ok.valid

lemma Fits.allowed (h : b.Fits Q d) : d.Allowed := by
  simpa only [sub_sub_cancel] using h.ok.allowed.sub h.sub.allowed

lemma Fits.width (h : b.Fits Q d) : d.Width b.mark := ⟨h.allowed, h.on⟩

lemma OK.fits_zero (h : b.OK Q) : b.Fits Q 0 :=
  ⟨h, by simpa, (HMat.onSet_eq_self_coe ..).mp (by simp)⟩

end Frame

variable {T : Tower} {W : Coh} (M : Mix T W a)

def mult (b : Frame a) (Q d : HMat ℕ) (m : LitMult T.E) :=
  M.act b (Q-d) Q m

lemma mult_on (b Q d m) :
    M.mult b Q d m :ₒ W.η.ob (M.obj b (Q-d)) ⟶ W.η.ob (M.obj b Q) :=
  M.act_on ..

@[simp] lemma src_mult (b Q d m) : (M.mult b Q d m).src = W.η.ob (M.obj b (Q-d)) :=
  M.src_act ..

@[simp] lemma tgt_mult (b Q d m) : (M.mult b Q d m).tgt = W.η.ob (M.obj b Q) :=
  M.tgt_act ..

lemma act_eq_mult (b Q R m) : M.act b Q R m = M.mult b R (R-Q) m := by
  rw [mult, sub_sub_cancel]

@[ext] structure Post (a : ℕ) where
  idx : ℕ
  lane : Lane a
deriving DecidableEq

namespace Post

variable (p : Post a)

/-- Marker axis. -/
def z := ξ p.idx

/-- The first auxiliary axis of the lane. -/
def u := μ p.lane 0

@[simp] lemma color_z : color p.z = .E := color_ξ _
@[simp] lemma color_u : color p.u = .E := color_μ ..

@[simp] lemma z_ne_u (q : Post a) : p.z ≠ q.u := ξ_ne_μ _ _ _
@[simp] lemma u_ne_z (q : Post a) : p.u ≠ q.z := (q.z_ne_u p).symm

def fr := Frame.unary p.idx p.lane

@[simp] lemma mark : p.fr.mark = {p.z} := rfl
@[simp] lemma slots : p.fr.slots = {p.lane} := rfl

lemma fr_mk (n) (l : Lane a) : (mk n l).fr = Frame.unary n l := rfl

@[simp] lemma valid : p.fr.Valid := Frame.valid_unary ..

lemma z_mem : p.z ∈ p.fr.mark := Finset.mem_singleton_self _

lemma μ_mem (j) : μ p.lane j ∈ p.fr.aux := by simp

@[simp] lemma u_mem : p.u ∈ p.fr.aux := p.μ_mem 0

@[simp] lemma z_axes : p.z ∈ p.fr.axes := p.fr.mark_sub p.z_mem
@[simp] lemma u_axes : p.u ∈ p.fr.axes := p.fr.aux_sub p.u_mem

def Apart (q : Post a) : Prop := p.fr.Apart q.fr

/-- Marker square. -/
def sq : HMat ℕ := (QMat.unitRow p.z).sq

/-- Centered ray used in one-marker tests. -/
def ray (c : ℚ) : HMat ℕ := (QMat.unitRow p.z - c • QMat.unitRow p.u).sq

/-- Admissible width with known marker mass. -/
structure OK (Q : HMat ℕ) (w : ℚ) : Prop where
  ok : p.fr.OK Q
  pos : 0 < w
  mark : Q.onSet p.fr.mark = w • p.sq

variable {p} {q : Post a}

lemma Apart.fr (h : p.Apart q) : p.fr.Apart q.fr := h

lemma Apart.symm (h : p.Apart q) : q.Apart p := h.fr.symm

lemma apart_iff : p.Apart q ↔ p.idx ≠ q.idx ∧ p.lane ≠ q.lane :=
  Frame.apart_unary

lemma Apart.idx (h : p.Apart q) : p.idx ≠ q.idx := (apart_iff.mp h).1
lemma Apart.lane (h : p.Apart q) : p.lane ≠ q.lane := (apart_iff.mp h).2
lemma Apart.z (h : p.Apart q) : p.z ≠ q.z := fun e => h.idx (ξ_inj.mp e)
lemma Apart.u (h : p.Apart q) : p.u ≠ q.u := fun e => h.lane (μ_inj.mp e).1

@[simp] lemma ray_zero (p : Post a) : p.ray 0 = p.sq := by simp [ray, sq]

end Post
end OAI.NumberTheory.BSD.RADCOM.Mix
