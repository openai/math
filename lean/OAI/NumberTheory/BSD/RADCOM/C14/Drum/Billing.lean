module
public import OAI.NumberTheory.BSD.RADCOM.C14.Ladder.Reward
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Lifting
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxPartition

/-! # Comparing rate bills by ordinary rewards -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Here] {D : Drum W}

def atBox (F : ℝ → Thread W) (B : Box) : ℝ → Strip W :=
  fun t => F t B

def atZero (F : ℝ → Thread W) (B : Box) : ℝ → W.G.Back.Cut :=
  fun t => F t B 0

variable {F J : ℝ → Thread W} {a : ℝ}

namespace Chord
variable (f : D.Chord F)
include f

omit [W.Here] in
theorem at_zero (B) : Ladder (D.full B 0) (atZero F B) :=
  (f.eval B).eval 0

omit f [W.Here] in
theorem zero_ceil (hi : Ceil F a) (B) : Ceil (atZero F B) a :=
  fun _ ht => congrFun (congrFun (hi ht) B) 0

variable [BackAPI] (h : D.Good)
include h

variable {B : Box} {V : Strip W}

/-- Restriction of scores to the strip. -/
theorem restrict (v : D.Stable B V) :
    D.Graded B V (fun t => V ⊓ F t B) where
  toLadder := (f.eval B).map (V ⊓ ·) (fun _ _ l _ => inf_le_inf_left _ l)
    (inf_eq_left.mpr v.le_full) (inf_bot_eq _)
  stable _ := v.inf h (f.stable _ _)

variable [BackLocal] [DrumAPI]

theorem bill_bounds (nn : F 0 = D.full) (v : D.Stable B V) :
    B.nuLo * reward (atZero F B) (V 0) ≤ D.bill B (atBox F B) V ∧
    D.bill B (atBox F B) V ≤ B.nuHi * reward (atZero F B) (V 0) := by
  have g := f.restrict h v
  have eg : V ⊓ F 0 B = V := nn ▸ inf_eq_left.mpr v.le_full
  have e : reward (atZero F B) (V 0) = pay (fun t => len ((V ⊓ F t B) 0)) :=
    pay_congr fun _ => congrArg len (inf_comm ..)
  rw [e]
  exact ⟨g.nuLo h eg _, g.nuHi h eg _⟩

variable {U : Thread W}

theorem bill_split (v : D.Splits B U) {ι : Type} [Fintype ι] {A : ι → Box}
    (s : B.Split A) :
    D.bill B (atBox F B) (U B) =
      ∑ i, D.bill (A i) (atBox F (A i)) (U (A i)) := by
  simp only [bill, payRate]
  rw [← pay_sum]
  exact pay_congr fun t =>
    (v.inf h ((f.stitched t).splits h B)).rate_sum h s

open Filter

/-- Transfer a bound on ordinary rewards uniform over subbands
to a bound on rate bills. -/
theorem bill_compare (j : D.Chord J)
    (fn : F 0 = D.full) (jn : J 0 = D.full)
    (v : D.Splits B U) {c : ℝ} (hc : 0 ≤ c)
    (each : ∀ I, I ≤ B.band → let A := B.withBand I
      reward (atZero F A) (U A 0) - reward (atZero J A) (U A 0) ≤
        c * W.r (D.S A 0)) :
    D.bill B (atBox F B) (U B) - D.bill B (atBox J B) (U B) ≤
      B.nuHi * c * W.r (D.S B 0) := by
  obtain ⟨a,ha,hi⟩ := ((eventually_ge_atTop 0).and j.eventually_ceil).exists
  apply B.band.le_of_subdivision (a * D.ρ * B.h)
  intro ι _ I part
  let A i := B.withBand (I i)
  have s : B.Split A := ⟨part, fun _ => rfl⟩
  rw [f.bill_split h v s, j.bill_split h v s, h.rank_S, ← s.sum_mass,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← h.rank_S (A i) 0]
  have st := v.part s i
  have jf := (j.at_zero (A i)).reward_le (zero_ceil hi (A i)) (st.le_full 0)
  have nl : len (U (A i) 0) ≤ W.r (D.S (A i) 0) := by
    rw [← W.rk_H]
    exact len_mono (st.le_full 0)
  have l := (s.le i).1
  have err := mul_le_mul_of_nonneg_left
    (jf.trans (mul_le_mul_of_nonneg_left nl ha)) (A i).band.dNu_pos.le
  have p := mul_le_mul_of_nonneg_left (each (I i) l) (A i).band.nuHi_pos.le
  have q := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Band.nuHi_le_nuHi l) hc)
    (le_trans (Cut.len_nonneg _) nl)
  calc
    _ ≤ (A i).dNu * (a * W.r (D.S (A i) 0)) := by
      simp only [Band.dNu] at err ⊢
      linarith only [p, q, err, (f.bill_bounds h fn st).2, (j.bill_bounds h jn st).1]
    _ = _ := by rw [h.rank_S, Box.mass]; dsimp [A, Box.withBand]; ring

end Chord
end OAI.NumberTheory.BSD.RADCOM.C14.Drum
