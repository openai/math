module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.OneTest
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Chord
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Spot

/-!
# Early representation bound

For a nonnegative stitched flag F, any bounded screen H receiving
all nonnegative levels has eventual length bounded below by
multiplier times mean. At equality get sharpness.
Application: one-score coherent strip.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Here] (D : Drum W)

/-- Screen receiving a nonnegative stitched flag. -/
structure Plays (F : ℝ → Thread W) (H : Strip W) (N : ℝ) : Prop
    extends D.Screen H N, D.Chord F where
  nn : F 0 = D.full
  nonneg : 0 ≤ N
  receives (B w s) : 0 ≤ s → D.Receives B (F s B) w s (H w)

/-- With eventual rank upper bound. -/
structure Hit (F : ℝ → Thread W) (H : Strip W) (N : ℝ) : Prop
    extends D.Plays F H N where
  upper : len (H N) ≤ D.ρ * D.mean F

attribute [wt_fwd] Hit.toPlays Plays.toScreen Plays.toChord

variable {D} (h : D.Good) {F : ℝ → Thread W} {H : Strip W} {N : ℝ}

section
variable [BackAPI] [BackLocal] [DrumAPI] [FiniteSurvival] [Reel.Entropy]
include h

theorem Plays.entropy (x : D.Plays F H N) (B) :
    D.ρ * D.mean F ≤ len (H N) ∧
      (len (H N) = D.ρ * D.mean F → D.tape.Sharp H (D.ink B) B.mass) := by
  have hc : N < N+2 := by linarith
  rw [← x.toScreen.len_eq h x.nonneg hc.le]
  exact Reel.Entropy.main h.calibrated x.tree (x.nonneg.trans_lt hc)
    (x.stops.mono hc.le) (h.extra_ink B)
    (FiniteSurvival.survives h x.nonneg (h.floor_le_mean x.toLadder x.nn)
      (fun w _ => x.free w) x.stops
      (fun _ _ _ => x.fuel h x.nn (fun _ _ _ _ => x.receives _ _ _) ..) B)

theorem Plays.lower (x : D.Plays F H N) :
    D.ρ * D.mean F ≤ len (H N) :=
  (x.entropy h sample).1

theorem Hit.total_eq (x : D.Hit F H N) :
    len (H N) = D.ρ * D.mean F :=
  x.upper.antisymm (x.lower h)

theorem Hit.len_eq_large {w} (x : D.Hit F H N) (hw : N ≤ w) :
    len (H w) = D.ρ * D.mean F :=
  (x.toScreen.len_eq h x.nonneg hw).trans (x.total_eq h)

theorem Hit.sharp (x : D.Hit F H N) (B) :
    D.tape.Sharp H (D.ink B) B.mass :=
  (x.entropy h B).2 (x.total_eq h)

end

/-- Indicator. -/
def note (D : Drum W) (U : Thread W) (s : ℝ) : ℝ → Thread W :=
  fun t => rung D.full 0 t ⊔ rung U s t

variable {U : Thread W} {s a w : ℝ}

omit [W.Here] in
theorem note_low (l : U ≤ D.full) (s) {t} (ht : t ≤ 0) :
    D.note U s t = D.full := by
  rw [note, rung_of_le _ ht]
  exact sup_eq_left.mpr (((ladder_rung U s).le t).trans l)

omit [W.Here] in
theorem note_high (U : Thread W) (s) {t} (ht : 0 < t) :
    D.note U s t = rung U s t := by
  rw [note, ceil_rung _ _ ht, bot_sup_eq]

namespace Coherent
variable (x : D.Coherent U a)
include x

theorem le_full : U ≤ D.full := fun B => (x.stable B).le_full

theorem note_nn (s) : D.note U s 0 = D.full := note_low x.le_full s le_rfl

variable [BackAPI]
include h

theorem mean_note (hs : 0 ≤ s) : D.mean (D.note U s) = s * a := by
  have e (t) : D.frac (D.note U s t) =
      (if t ≤ 0 then 1-a else 0) + D.frac (rung U s t) := by
    rcases le_or_gt t 0 with ht|ht
    · rw [note_low x.le_full _ ht, h.frac_full, ite_eq_left ht, rung_of_le _ (ht.trans hs), x.frac h]
      ring
    · rw [note_high _ _ ht, ite_eq_right ht.not_ge, zero_add]
  rw [mean, pay_congr e, pay_add, pay_le_ite, pay_rung, x.frac h, frac_bot]
  ring

variable [DrumAPI]

theorem song_note (s) : D.Song (D.note U s) := by
  refine song_of ?_ ?_
  · have l := (ladder_rung D.full 0).sup (ladder_rung U s)
    rw [sup_eq_left.mpr x.le_full] at l
    exact l
  intro t
  rcases le_or_gt t 0 with ht|ht
  · rw [note_low x.le_full _ ht]
    exact h.coherent_full.canon h
  rw [note_high _ _ ht]
  rcases le_or_gt t s with l|l
  · rw [rung_of_le _ l]
    exact x.canon h
  · rw [ceil_rung _ _ l]
    exact h.coherent_bot.canon h

variable [BackLocal] [Reception]

theorem hit_spot (hs : 0 ≤ s) : D.Hit (D.note U s) (D.spot U s) s where
  toChord := (x.song_note h s).toChord
  nn := x.note_nn _
  nonneg := hs
  toScreen := h.screen_spot x.stable hs
  receives B w t ht d hd := by
    rcases ht.eq_or_lt with rfl|ht
    · rw [h.arrival_zero]; exact bot_le
    rw [note_high _ _ ht]
    rcases le_or_gt t s with l|l
    · rw [rung_of_le _ l]
      exact (h.arrival_mono hd ((x.stable B).regular w).le le_rfl ht.le l).trans
        (h.receives_spot _ _ _ _ d hd)
    · rw [ceil_rung _ _ l, Pi.bot_apply, h.arrival_bot hd]; exact bot_le
  upper := by
    rw [x.mean_note h hs, ← mul_assoc]
    exact h.len_spot_le x hs _

variable [FiniteSurvival] [Reel.Entropy]

theorem len_spot (hs : 0 ≤ s) (hw : s ≤ w) :
    len (D.spot U s w) = D.ρ * (s * a) := by
  rw [(x.hit_spot h hs).len_eq_large h hw, x.mean_note h hs]

theorem len_comap_spot (hs : 0 ≤ s) (hw : 0 < w)
    {B : Box} (hb : B.mass ≤ w) :
    len ((D.ev B w).comap (D.spot U s w)) ≤ W.r (D.S B w) * (s * a / w) := by
  rw [(h.mono_ev hb).len_comap, h.rank_S, ← mul_div_assoc, le_div_iff₀ hw, mul_comm _ w]
  refine (((x.hit_spot h hs).sharp h B).bound hb).trans ?_
  exact (mul_le_mul_of_nonneg_left (h.len_spot_le x hs w) B.mass_nonneg).trans_eq (by ring)

end Coherent

theorem oneTest [BackAPI] [BackLocal] [DrumAPI] [Reception]
    [FiniteSurvival] [Reel.Entropy] : OneTest where
  tape {W} _ {D} h {U a} x {s w} hs hw := by
    refine ⟨D.spot U s w, h.free_spot .., fun B => x.len_comap_spot h hs hw, ?_⟩
    intro B d hd low
    have q := h.receives_spot U B w s d hd
    rw [arrival, gate, h.ker_low h.p_mem hs hd low, inf_eq_left.mpr (by wt)] at q
    exact q

end OAI.NumberTheory.BSD.RADCOM.C14.Drum
