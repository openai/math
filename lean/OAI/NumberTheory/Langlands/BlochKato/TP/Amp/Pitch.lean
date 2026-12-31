module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Params

/-!
# Digit amplitude

A dyadic amplitude somewhat below the window cutoff; room to encode
slowly growing signals (the margin `room`, and a much smaller buffer
`hush`).
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Amp

open Scale Filter
open scoped NNReal ENNReal

def beat (n : ℕ) : ℕ := n + 1 - 4 * ⌈Real.sqrt (n + 1)⌉₊

def drone : HZ := uf.cls fun n => 2 ^ beat n

def pitch : HR := drone.intReal

def room : HR := topCut / pitch

def hush : HR := (N ^ (0.01 : ℝ)).exp

lemma drone_pos : 0 < drone := by growth unfold [drone]

lemma drone_dvd : drone ∣ Q := by
  apply (cls_dvd ..).mpr
  filter_upwards with n
  simp only [q, Nat.cast_pow, Nat.cast_ofNat]
  exact pow_dvd_pow 2 (Nat.sub_le _ _)

lemma den_drone : Den drone := den_Q.of_dvd drone_pos drone_dvd

lemma pitch_cls : pitch = uf.cls (fun n => (2 : ℝ) ^ beat n) := by
  unfold pitch drone
  ultra with n
  simp

lemma one_le_pitch : 1 ≤ pitch := den_drone.one_le
lemma pitch_pos : 0 < pitch := zero_lt_one.trans_le one_le_pitch
lemma room_pos : 0 < room := div_pos (zero_lt_one.trans_le topCut_ge) pitch_pos
lemma pitch_mul_room : pitch * room = topCut := mul_div_cancel₀ _ pitch_pos.ne'
lemma one_le_hush : 1 ≤ hush := by growth unfold [hush] [huge_N]
lemma hush_pos : 0 < hush := zero_lt_one.trans_le one_le_hush

end OAI.NumberTheory.Langlands.BlochKato.TP.Amp
