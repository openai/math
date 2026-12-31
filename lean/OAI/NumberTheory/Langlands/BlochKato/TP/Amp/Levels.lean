module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Pitch

/-!
# Headroom estimates for encoding slow signals
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Amp
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands

open Scale Filter
open scoped NNReal ENNReal

lemma beat_exact : ∀ᶠ n in uf.f, beat n + 4 * ⌈Real.sqrt (n + 1)⌉₊ = n + 1 := by
  growth unfold [beat] [huge_N]

private lemma room_eqn :
    room = (uf.cls fun n => (2:ℝ) ^ (4 * ⌈Real.sqrt (n + 1)⌉₊)) * (-N.sqrt).exp := by
  apply (div_eq_iff pitch_pos.ne').mpr
  rw [mul_right_comm, pitch_cls]
  apply congrArg (· * (-N.sqrt).exp)
  unfold Q
  ultra
  filter_upwards [beat_exact] with n hn
  simp [q, ← pow_add, add_comm _ (beat n), hn]

/-- Log headroom is bounded above and below by fixed multiples of √N. -/
lemma room_lower : N.sqrt.exp ≤ room := by
  rw [room_eqn]
  growth +allPairs [huge_N]

lemma room_upper : room ≤ (4*N.sqrt).exp := by
  rw [room_eqn]
  growth +allPairs [huge_N]

lemma hush_huge : Huge hush := by
  growth unfold [hush] [huge_N]

lemma qp_hush {x : HR} (hx : QP x) : PowerGap x hush := by
  growth +allPairs unfold [hush] [hx, huge_N]

lemma hush_room : PowerGap hush room := by
  growth unfold [hush] [room_lower, huge_N]

lemma room_huge : Huge room := by growth [hush_room, room_pos]

lemma one_le_room : 1 ≤ room := by growth [room_huge]

lemma room_pitch : PowerGap room pitch := by
  growth unfold [q] [pitch_mul_room, room_pos, room_upper, huge_N]

lemma pitch_huge : Huge pitch := by growth [room_pitch, pitch_pos]

lemma pitch_le : pitch ≤ topCut := by growth [pitch_mul_room, pitch_pos, one_le_room]

lemma pitch_log_lower : Q.intReal.log - 5*N.sqrt ≤ pitch.log := by
  growth [pitch_mul_room, pitch_pos, Q_pos, room_upper, huge_N]

lemma pitch_log : pitch.log / Q.intReal.log ≈ₙ 1 := by
  have ne : Q.intReal.log ≠ 0 := by growth [Q_log, huge_N]
  change Infinitesimal (pitch.log / Q.intReal.log - 1)
  rw [div_sub_one ne]
  growth [pitch_log_lower, pitch_le, pitch_pos, Q_log, Q_pos, huge_N]

lemma fits {x : HR} (hx : Moderate hush x) : pitch * x ≤ topCut := by
  have : x ≤ room := by growth [hx, hush_room, room_pos]
  rw [← pitch_mul_room]
  exact mul_le_mul_of_nonneg_left this pitch_pos.le

end OAI.NumberTheory.Langlands.BlochKato.TP.Amp
