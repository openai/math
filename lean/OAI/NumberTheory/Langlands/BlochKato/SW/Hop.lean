module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Tick
import OAI.NumberTheory.Langlands.BlochKato.SW.Gain
import OAI.NumberTheory.Langlands.BlochKato.Cal.ChannelTable
import OAI.NumberTheory.Langlands.BlochKato.SW.Paint

/-!
# Positive-weight hop

When a relative badge and an axis badge form a tandem, their
discrepancy is an opposite-axis song transferred through an actual
channel, including all clearing factors.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open Test

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} {L : Leak H W}
  {p : B.C.split} {w : W.Dot p}

structure Hop (_H : Hall B T) : Prop where
  sound : _H.Sound
  movie : B.SW
  pos : B.τ.w < 0

def Badge.drop (a : Badge H) :=
  Real.exp (B.τ.w * (if a.seat.low then -a.y else a.y))

namespace Wave

variable (p)

def arch (W : Wave B) (w : W.Dot p) (j : ℤ) (i : Bool) :=
  opPin (B.τ.U (if i then W.position w j else (W.position w j)⁻¹))

def zip (W : Wave B) (j : ℤ) (i : Bool) : W.Op p :=
  fun z =>
    let g := W.label (.leg j) z.1 z.2
    B.τ.V _ (if i then g else g⁻¹)

def shaft (W : Wave B) (g : Gear B) (i : Bool) : W.Song p :=
  if i then fun z => (g.pair p _).ver (W.label .v z.1 z.2)
  else fun z => (g.pair p _).hor (W.label .h z.1 z.2)

lemma conj_h (z : W.Ω p) :
    IsConj (B.C.label _ (B.C.phi _ p))⁻¹ (W.label .h z.1 z.2) := by
  rw [isConj_iff]
  refine ⟨B.C.label _ z.2.1.val.2,?_⟩
  change _ = (B.C.label _ (z.2.1.val.2 * _ * _))⁻¹
  simp [mul_assoc]; rfl

lemma conj_v (z : W.Ω p) (j : ℤ) :
    W.label (.leg j) z.1 z.2 * W.label .h z.1 z.2 * (W.label (.leg j) z.1 z.2)⁻¹ =
      W.label .v z.1 z.2 :=
  mul_inv_eq_iff_eq_mul.mpr (B.C.record_leg_flag ..).symm

end Wave

private lemma song_shaft {b : Badge H} {i} (x : Pole p w b i) :
    b.song (1 : Key W p) = W.shaft p H.gear i := by
  funext z
  rw [Badge.song,Key.op_one,Pi.one_apply,Matrix.one_mul, Wave.song,
    Seat.signal,x.patch,x.beam]
  cases i <;> rfl

namespace Hop
variable (h : Hop H) {a c d : Badge H} {j : ℤ} {i : Bool} {S : ℝ}
include h

lemma right (a : Badge H) : a.right = !a.seat.low := by
  simp [Badge.right,Seat.right,h.pos]

private lemma gram (x : TimeGroup B.C.base.G) (m : B.C.paint x.2 = 1) :
    (opPin (B.τ.U x))ᴴ * opPin (B.τ.U x) =
      Real.exp (B.τ.w * (-x.1.toAdd)) • (1 : Box n) := by
  have s := (Tinting.spin h.movie.tint.toArch
    (show B.C.paint x.2⁻¹ = 1 by simp [m])).pin
  rw [Reel.Tint.U, Reel.Tint.rep, pin_smul,conjTranspose_smul,star_trivial,
    smul_mul_assoc,mul_smul_comm,s.left,smul_smul,← Real.exp_add,add_halves]

variable (r : Rail p w a i j S)
include r

lemma gain :
    (W.arch p w j i)ᴴ * W.arch p w j i = a.drop • (1 : Box n) := by
  have m := (r.present.lit r.beam).paint
  rw [Wave.arch,Badge.drop,r.low]
  split
  · rw [h.gram _ m,r.present.time r.beam]
  · rw [h.gram _ (by simp [m])]
    simp [r.present.time r.beam]

lemma channel [NeZero n] :
    Channel w i (!i) (W.zip p j i) (W.arch p w j i) := by
  have g := r.present.lit r.beam
  cases i
  · exact (W.tunes w).opInv g.path (valid_pattern h.movie) g.dye g.paint () none 1 1
  · exact (W.tunes w).op g.path () none 1 1

private lemma relative (z : W.Ω p) :
    a.song (1 : Key W p) z =
      if i then W.lyric p j z else W.zip p j false z * W.lyric p j z := by
  have rt : a.seat.right B = !i := by rw [← r.low]; exact h.right _
  rw [Badge.song,Key.op_one,Pi.one_apply,Matrix.one_mul, Wave.song,
    Seat.signal,r.patch,r.beam]
  simp only [rt]
  cases i <;> rfl

lemma jump (x : Pole p w c i) (y : Pole p w d (!i)) :
    ∀ᶠ z in w.f, c.m • a.song (1 : Key W p) z - c.song (1 : Key W p) z =
      W.zip p j i z * d.song (1 : Key W p) z := by
  rw [x.m,song_shaft x,song_shaft y]
  filter_upwards [(r.present.lit r.beam).dye] with z hz
  have e : H.gear.den p • W.lyric p j z =
      W.shaft p H.gear true z + W.zip p j true z * W.shaft p H.gear false z := by
    have t := h.sound.gear.split h.pos _ p.prop _ _ (Wave.conj_h p z) _ hz
    rw [Nat.cast_smul_eq_nsmul, Wave.conj_v] at t
    exact t
  rw [h.relative r]
  cases i
  · have v : W.zip p j false z * W.zip p j true z = 1 := by
      simp only [Wave.zip,Bool.false_eq_true, ↓reduceIte]
      rw [← h.movie.tint.V_mul' _ _ hz,inv_mul_cancel,h.movie.tint.V_one]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [← Matrix.mul_smul,e, Matrix.mul_add,← Matrix.mul_assoc,v,Matrix.one_mul,
      add_sub_cancel_right]
  · rw [ite_eq_left rfl,e,add_sub_cancel_left]; rfl

lemma hear [NeZero n] (x : Pole p w c i) (y : Pole p w d (!i))
    {m : Type} [Fintype m] {A : Audio w m} {σ δ : Vox n m}
    (s : Sung p A d 1 σ) (duo : Duo p A a c 1 1 δ) :
    ‖δ‖^2 = a.drop * ‖σ‖^2 := by
  have ar : a.right = !i := by rw [h.right,r.low]
  have dr : d.right = i := by rw [h.right,y.low,Bool.not_not]
  rw [Sung,dr,y.m] at s
  rw [Duo,ar] at duo
  have e : c.m • δ = W.arch p w j i * (H.gear.den p • σ) :=
    A.unique (A.congr duo (h.jump r x y) rfl) (A.mul (h.channel r) s)
  rw [x.m,Matrix.mul_smul] at e
  have v : δ = W.arch p w j i * σ :=
    smul_right_injective _ (show (H.gear.den p : ℝ) ≠ 0 by exact_mod_cast (h.sound.gear.pos p).ne')
      (by simpa only [Nat.cast_smul_eq_nsmul] using e)
  rw [v,gain_sq (h.gain r)]

end Hop

end OAI.NumberTheory.Langlands.BlochKato.SW
