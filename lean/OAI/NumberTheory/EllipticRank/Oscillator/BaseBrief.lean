module
public import OAI.NumberTheory.EllipticRank.Oscillator.Terse
public import OAI.NumberTheory.RankCircuits.Lantern.Perusal
public import OAI.NumberTheory.EllipticRank.Brief
import all OAI.NumberTheory.RankCircuits.ScaleSeq
import all OAI.NumberTheory.EllipticRank.Scale

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth ScaleSeq
open scoped Igneous.Rack

namespace Igneous
open Ramp

section Any

variable (b : Budget) (i : ℕ)

@[brief] theorem brief_Qbits : Brief b (Qbits i) := by rw [Qbits_def]; brief
@[brief] theorem brief_QN : Brief b (QN i) := by unfold QN; brief
@[brief] theorem brief_Q : Brief b (Q i) := by unfold Q; brief
@[brief] theorem brief_Slackbits : Brief b (Slackbits i) := by unfold Slackbits; brief
@[brief] theorem brief_SlackN : Brief b (SlackN i) := by unfold SlackN; brief
@[brief] theorem brief_Slack : Brief b (Slack i) := by unfold Slack; brief

@[brief] theorem brief_powerN (e : ℕ) : Brief b (powerN i e) := by unfold powerN; brief

@[brief] theorem brief_job (E : EC.Env) : Brief b (job E) := by unfold job; brief

@[brief] theorem brief_radioCfg : Brief b radioCfg := by unfold radioCfg; brief

@[brief] theorem brief_rack : Brief b rack := by unfold rack; brief

end Any

theorem terse_info {I : Obj.{0}} (h : Terse I) [HFinite I]
    (s : (QS 30000).Mod (info I)) (x : I) : Terse x :=
  Brief.small h s x

theorem terse_card {I : Obj.{0}} (h : Terse I) [HFinite I]
    (s : (hcard I : ℝˢ) ≤ Q 30000) : ∀ x : I, Terse x := by
  apply terse_info h
  have : info I ≤ hcard I := by
    standardize
    cases Nat.card I with
    | zero => simp
    | succ n => exact Real.log_le_self (by positivity)
  trop [info_nonneg I]

private theorem terse_fin {n : ℕˢ} (h : Terse n)
    (s : (n : ℝˢ) ≤ Q 30000) : ∀ x : HFin n, Terse x := by
  apply terse_card (by brief)
  have : hcard (HFin n) = n := by standardize; simp
  rwa [this]

@[brief] theorem terse_Level : ∀ i : Level, Terse i :=
  terse_fin (by brief) (by trop)

@[brief] theorem terse_Copy : ∀ i : Copy, Terse i :=
  terse_fin (by brief) (by trop)

@[brief] theorem terse_Marker : ∀ i : Marker, Terse i :=
  terse_fin (by brief) (by trop)

@[brief] theorem terse_Mask : ∀ i : Mask, Terse i :=
  terse_fin (by brief) (by trop)

@[brief] theorem terse_Batch : ∀ i : Batch, Terse i :=
  terse_fin (by brief) (by trop)

@[brief] theorem terse_BitSlot : ∀ i : BitSlot, Terse i :=
  terse_fin (by brief) (by trop)

@[brief] theorem terse_Col : ∀ i : Col, Terse i :=
  terse_card (by brief) (by trop [col_card_bound])

@[brief] theorem terse_Row : ∀ i : Row, Terse i :=
  terse_card (by brief) (by trop [row_card_bound])

theorem bit_card_bound : (hcard Bit : ℝˢ) ≤ Q 501 := by
  have : (hcard Bit : ℝˢ) ≤ hcard Col := by
    standardize; simp only [Rack.Col, Nat.card_sum, Nat.cast_add]
    exact le_add_of_nonneg_left (by positivity)
  exact this.trans col_card_bound.le

@[brief] theorem terse_Bit : ∀ i : Bit, Terse i :=
  terse_card (by brief) (by trop [bit_card_bound])

@[brief] theorem terse_Axis : ∀ i : Axis, Terse i := by
  apply terse_card (by brief)
  have : (hcard Axis : ℝˢ) = (hcard Row : ℝˢ) * hcard Col := by standardize; simp
  have : 0 ≤ (hcard Col : ℝˢ) := by standardize; positivity
  trop [row_card_bound,col_card_bound]

@[brief] theorem terse_Tile : ∀ i : Tile, Terse i := by
  apply terse_info (by brief)
  have : hcard Tile = tileCount := by standardize; simp
  rw [info,this]
  trop [tileCount_log]

@[brief] theorem terse_bool : ∀ i : fixed Bool, Terse i := by
  apply terse_card (by brief)
  have : (hcard (fixed Bool) : ℝˢ) = 2 := by standardize; simp
  trop

@[brief] theorem terse_hide : ∀ i : IPred Bit, Terse i := by
  apply terse_info (by brief)
  rw [info_array]
  have : info (fixed Prop) = hlog 2 := by standardize; simp
  have : 0 ≤ (hcard Bit : ℝˢ) := by standardize; positivity
  trop [bit_card_bound,hlog_two]

variable {E : EC.Env}

@[brief] theorem terse_Registry : ∀ i : Registry E, Terse i :=
  terse_info (by brief) (by trop [info_registry E])

@[brief] theorem terse_Packet : ∀ i : Packet E, Terse i :=
  terse_info (by brief) (by trop [info_packet_bound E])

end Igneous
