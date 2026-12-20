module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Basket

/-!
# Slot flags

`Chord` a stitched flag (uniform fractions), `Song` a coherent flag.
For survival we just need chord properties plus reception.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} (D : Drum W)

def frac (U : Thread W) : ℝ := len (U sample 0) / D.ρ

def mean (F : ℝ → Thread W) : ℝ := pay (fun s => D.frac (F s))

structure Chord (F : ℝ → Thread W) : Prop extends Ladder D.full F where
  stitched (s) : D.Stitched (F s) (D.frac (F s))

structure Song [W.Here] (F : ℝ → Thread W) : Prop extends D.Chord F where
  coherent (s) : D.Coherent (F s) (D.frac (F s))

@[simp] theorem frac_bot : D.frac ⊥ = 0 := by simp [frac]

variable {D} {F G : ℝ → Thread W} {a b : ℝ} {U : Thread W}

@[wt] theorem Chord.graded (f : D.Chord F) (B) :
    D.Graded B (D.full B) (fun s => F s B) where
  toLadder := f.eval B
  stable s := (f.stitched s).stable B

attribute [wt_fwd] Song.toChord Chord.stitched

theorem Chord.stable (f : D.Chord F) (s B) : D.Stable B (F s B) :=
  (f.stitched s).stable B

theorem Chord.adjust (f : D.Chord F) {k} (r : ℝ → ℝ) (adj : GaloisConnection k r) :
    D.Chord (fun t => F (k t)) :=
  ⟨f.comp r adj, fun _ => f.stitched _⟩

theorem Chord.bumped (f : D.Chord F) (c) : D.Chord (bump F c) :=
  f.adjust (· + c) (fun _ _ => sub_le_iff_le_add)

theorem Chord.total (f : D.Chord F) (B w) :
    pay (fun s => len (F s B w)) = W.r (D.S B w) * D.mean F := by
  rw [mean, ← pay_const_mul]
  exact pay_congr fun _ => (f.stitched _).len ..

variable [W.Here]

theorem song_of (l : Ladder D.full F) (f : ∀ s, D.Coherent (F s) (D.frac (F s))) :
    D.Song F :=
  ⟨⟨l, fun _ => (f _).toStitched⟩, f⟩

theorem Song.adjust (f : D.Song F) {k} (r : ℝ → ℝ) (adj : GaloisConnection k r) :
    D.Song (fun t => F (k t)) :=
  song_of (f.comp r adj) fun _ => f.coherent _

theorem Song.bumped (f : D.Song F) (c) : D.Song (bump F c) :=
  f.adjust (· + c) (fun _ _ => sub_le_iff_le_add)

theorem Song.coherent_after (f : D.Song F) (s) :
    D.Coherent (after F s) (D.frac (after F s)) := by
  obtain ⟨t,_,e⟩ := f.step.exists_after s
  rw [← e]
  exact f.coherent _

variable (h : D.Good)
include h

theorem Stitched.frac (x : D.Stitched U a) : D.frac U = a := by
  rw [Drum.frac, x.len_sample h, mul_div_cancel_left₀ _ h.pos.ne']

theorem Stitched.canon (x : D.Stitched U a) : D.Stitched U (D.frac U) := by
  rwa [x.frac h]

theorem Coherent.canon (x : D.Coherent U a) : D.Coherent U (D.frac U) := by
  rwa [x.frac h]

theorem Good.frac_mono : Monotone D.frac :=
  fun _ _ l => div_le_div_of_nonneg_right (len_mono (l _ _)) h.pos.le

theorem Good.mean_mono (f : Ladder D.full F) (g : Ladder D.full G) (l : F ≤ G) :
    D.mean F ≤ D.mean G :=
  f.pay_mono g D.frac fun _ => h.frac_mono (l _)

variable [BackAPI]

theorem Good.frac_full : D.frac D.full = 1 := by
  rw [frac, h.len_full, mass_sample, mul_one, div_self h.pos.ne']

theorem Good.mean_rung (a) : D.mean (rung D.full a) = a := by
  rw [mean, pay_rung, h.frac_full, frac_bot, sub_zero, mul_one]

theorem Good.mean_bump (f : Ladder D.full F) (a) :
    D.mean (bump F a) = D.mean F + a := by
  rw [mean, f.pay_bump, h.frac_full, frac_bot, sub_zero, mul_one]; rfl

theorem Good.floor_le_mean (f : Ladder D.full F) (ha : F a = D.full) :
    a ≤ D.mean F :=
  (h.mean_rung a).symm.trans_le
    (h.mean_mono (ladder_rung ..) f (f.rung_le ha))

theorem Good.mean_le_ceil (f : Ladder D.full F) (ha : Ceil F a) :
    D.mean F ≤ a :=
  (h.mean_mono f (ladder_rung ..) (f.le_rung ha)).trans_eq (h.mean_rung a)

variable [DrumAPI]

theorem Good.song_rung (a) : D.Song (rung D.full a) :=
  song_of (ladder_rung ..) fun s => by
    rcases le_or_gt s a with hs|hs
    · rw [rung_of_le _ hs]
      exact h.coherent_full.canon h
    · rw [ceil_rung _ _ hs]
      exact h.coherent_bot.canon h

variable [BackLocal] {B : Box} {V : Strip W} {J : ℝ → Strip W}

theorem Graded.nuLo (g : D.Graded B V J) (nn : J 0 = V) (w) :
    B.nuLo * pay (fun s => len (J s w)) ≤ D.payRate B J := by
  rw [← pay_const_mul]
  exact g.pay_le_nonneg g.toLadder nn nn
    (fun U => B.nuLo * len (U w)) (D.rate B) (by simp)
    fun _ _ => (g.stable _).nuLo_le_rate h _

theorem Graded.nuHi (g : D.Graded B V J) (nn : J 0 = V) (w) :
    D.payRate B J ≤ B.nuHi * pay (fun s => len (J s w)) := by
  rw [← pay_const_mul]
  exact g.pay_le_nonneg g.toLadder nn nn
    (D.rate B) (fun U => B.nuHi * len (U w)) (by simp)
    fun _ _ => (g.stable _).rate_le_nuHi h _

theorem Chord.fuel (f : D.Chord F) (nn : F 0 = D.full)
    {H : Strip W} (recv : ∀ B u s, 0 ≤ u → 0 ≤ s → D.Receives B (F s B) u s (H u))
    (B w) :
    ∃ k, D.Fuel H (D.mean F) B w k := by
  refine h.basket_fuel (f.graded B) (congrFun nn B) ?_ (recv B)
  rw [mul_assoc, ← f.total B w]
  exact (f.graded B).nuLo h (congrFun nn B) _

end OAI.NumberTheory.BSD.RADCOM.C14.Drum
