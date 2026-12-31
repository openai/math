module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Wave.Rotor
public import OAI.NumberTheory.Langlands.BlochKato.SW.Book

/-!
# Zero-weight recursion through a rotor channel

A tick: move one leg in physical songs, then hear. In the archimedean
audio, the turn is by the rotor. Also works with a projection key,
provided it commutes with the physical turn.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open Test

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} {L : Leak H W}
  {p : B.C.split} {w : W.Dot p} {m : Type}

abbrev Vox (n : ℕ) (m : Type) := Matrix (Sq n) m ℂ

section
variable [NeZero n] (p) (A : Audio w m)

def Sung (b : Badge H) (k : Key W p) (σ : Vox n m) :=
  A b.right (b.song k) (b.m • σ)

def Duo (a c : Badge H) (k g : Key W p) (δ : Vox n m) :=
  A a.right (c.m • a.song k - c.song g) (c.m • δ)

end

def Key.act {q : Nat.Primes} (k : Key W q) (s : W.Song q) : W.Song q :=
  fun z => k.op z * s z

lemma Key.act_one {q : Nat.Primes} (s : W.Song q) : Key.act 1 s = s := by
  funext z; exact Matrix.one_mul (s z)

lemma Key.op_one {q : Nat.Primes} : (1 : Key W q).op = 1 := rfl

namespace Wave
variable (W p)

def lyric (j : ℤ) : W.Song p :=
  fun z => B.Y.O _ (W.label (.leg j) z.1 z.2)

def kick : W.Song p :=
  fun z => B.Y.kick B.τ _ (W.label .v z.1 z.2)

end Wave

structure Tick (_H : Hall B T) : Prop where
  sound : _H.Sound
  movie : B.SW
  zero : B.τ.w = 0

namespace Tick

variable (h : Tick H) {a b c : Badge H} {i : Bool} {j : ℤ} {S : ℝ}
include h

lemma step (lit : W.Lit w j) :
    ∀ᶠ z in w.f, W.lyric p (j+1) z = W.turn p z * W.lyric p j z + W.kick p z := by
  have e (z : W.Ω p) : W.label (.leg (j+1)) z.1 z.2 =
      W.label .v z.1 z.2 * W.label (.leg j) z.1 z.2 := by
    change B.C.record _ (B.C.leg _ (j+1) z.2) = _
    rw [Reel.leg_add_right,zpow_one,Reel.record_mul]; rfl
  filter_upwards [lit.dye] with z hz
  rw [Wave.lyric,e,h.movie.hidden.recur _ _ _ (W.dye_v p z) hz]; rfl

lemma right (b : Badge H) : b.right = false := by simp [Badge.right,Seat.right,h.zero]

lemma one (b : Badge H) : b.m = 1 := by
  unfold Badge.m
  cases b.seat.patch
  · rfl
  · exact (h.sound.gear.zero h.zero _ 0).1

lemma rail (r : Rail p w a i j S) (k : Key W p) :
    a.song k = k.act (W.lyric p j) := by
  funext
  have right : a.seat.right B = false := h.right _
  simp only [Badge.song,Wave.song,Seat.signal,r.patch,right,r.beam]
  rfl

lemma pole (u : Pole p w c true) (k : Key W p) :
    c.song k = k.act (W.kick p) := by
  funext
  simp only [Badge.song,Wave.song,Seat.signal,u.patch,u.beam,(h.sound.gear.zero h.zero _ _).2]
  rfl

variable [NeZero n] {A : Audio w m} {σ δ : Vox n m} {k : Key W p}

lemma hear (r : Rail p w a i j S) (s : Sung p A a k σ) :
    A false (k.act (W.lyric p j)) σ := by
  rwa [Sung,h.right,h.one,one_smul,h.rail r] at s

lemma clap (u : Pole p w c true) (s : Sung p A c k σ) :
    A false (k.act (W.kick p)) σ := by
  rwa [Sung,h.right,h.one,one_smul,h.pole u] at s

lemma duo (r : Rail p w a i j S) (u : Pole p w c true) (d : Duo p A a c k k δ) :
    A false (k.act (W.lyric p j) - k.act (W.kick p)) δ := by
  rwa [Duo,h.right,h.one,one_smul,one_smul,h.rail r,h.pole u] at d

lemma channel (lit : W.Lit w j) :
    Channel w false false (W.turn p) (W.rotor p w) :=
  (W.spokes p w lit h.movie h.zero).1.channel

variable {l : ℤ} {u v : Vox n m}

lemma forward (lit : W.Lit w j) (plus : l = j+1)
    (com : Commute (W.turn p) k.op)
    (o : A false (k.act (W.lyric p j)) u)
    (c : A false (k.act (W.kick p)) v) :
    A false (k.act (W.lyric p l)) (W.rotor p w * u + v) := by
  subst l
  refine A.congr (A.add (A.mul (h.channel (p:=p) lit) o) c) ?_ rfl
  filter_upwards [h.step (p:=p) lit] with z hz
  have e : W.turn p z * k.op z = k.op z * W.turn p z := congrFun com.eq z
  simp only [Pi.add_apply,Key.act,hz,Matrix.mul_add, ← Matrix.mul_assoc,e]

variable {i' : Bool} {S' : ℝ}

lemma shift (x : Rail p w a i l S) (y : Rail p w b i' j S') (z : Pole p w c true)
    (plus : l = j+1) (com : Commute (W.turn p) k.op)
    (ax : Sung p A a k σ) (ay : Sung p A b k u) (az : Sung p A c k v) :
    σ - v = W.rotor p w * u :=
  sub_eq_iff_eq_add.mpr (A.unique (h.hear x ax)
    (h.forward (y.present.lit y.beam) plus com (h.hear y ay) (h.clap z az)))

lemma square {r : Badge H} (x : Rail p w a i l S) (y : Rail p w b i' j S')
    (z : Rail p w r i' j S') (q : Pole p w c true)
    (plus : l = j+1)
    (ax : Sung p A a 1 σ) (ay : Sung p A b 1 u) (d : Duo p A r c 1 1 δ) :
    δ = (1 + W.rotor p w) * u - σ := by
  have by' := h.hear y ay
  have kick := A.sub by' (h.duo z q d)
  rw [sub_sub_cancel] at kick
  have s := A.unique (h.hear x ax)
    (h.forward (y.present.lit y.beam) plus (by rw [Key.op_one]; exact Commute.one_right _) by' kick)
  rw [Matrix.add_mul,Matrix.one_mul,s]
  abel

lemma bridge {d : Badge H}
    (x : Rail p w a i l S) (y : Pole p w c true)
    (z : Rail p w b i' j S') (q : Pole p w d true)
    (plus : l = j+1) (com : Commute (W.turn p) k.op) (wire : k.Wired w false)
    (ax : Sung p A a k σ) (ay : Sung p A c 1 u) (duo : Duo p A b d k k δ) :
    σ = W.rotor p w * δ + (1+W.rotor p w) * (k.proj * u) := by
  have kick := h.clap y ay
  rw [Key.act_one] at kick
  have v : A false (k.act (W.kick p)) (k.proj * u) := A.mul wire.channel kick
  have s := A.add (h.duo z q duo) v
  rw [sub_add_cancel] at s
  rw [A.unique (h.hear x ax) (h.forward (z.present.lit z.beam) plus com s v),
    Matrix.add_mul,Matrix.mul_add,Matrix.one_mul]
  abel

end Tick

end OAI.NumberTheory.Langlands.BlochKato.SW
