module

public import OAI.NumberTheory.ABC.Cost.TailSpec
import OAI.NumberTheory.ABC.Cost.TailRectangle
import OAI.NumberTheory.ABC.Cost.UpperBasic
import OAI.NumberTheory.ABC.ScaleLogs

noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open Fintype (card)
open Real (log exp)

variable (σ : Scale)

/-- Threshold between few and many selected channels in StackRank. -/
private def thresh := σ.beta * σ.n / 2

/-- Budget for the log number of labels. -/
private def labelCost := 1001 * σ.n * σ.B

/-- Adjustment to horizontal log rank relative to full input dimension. -/
private def adjust := 2 * σ.n + thresh σ * (-σ.lam * σ.B)

/-- Vertical log-rank budget. -/
private def vertical := labelCost σ + (σ.n * σ.B + σ.n * (σ.cmask * σ.B))

private theorem common_rate :
    thresh σ * (-σ.lam * σ.B) = σ.n * (-(σ.S ^ 185) / 2) := by
  have hs := σ.S_pos
  unfold thresh Scale.beta Scale.lam Scale.B
  field_simp

/-- With many tiny errors the saving is adequate even paying for all labels. -/
private theorem rate_with_labels :
    labelCost σ + thresh σ * (-σ.kappa * σ.B) ≤ thresh σ * (-σ.lam * σ.B) := by
  have hs := σ.one_le_S
  have spos : 0 < σ.S := zero_lt_one.trans_le hs
  have left :
      labelCost σ + thresh σ * (-σ.kappa * σ.B) =
      σ.n * (1001 * σ.S ^ 200 - σ.S ^ 201 / 2) := by
    unfold labelCost thresh Scale.beta Scale.kappa Scale.B
    field_simp
    ring
  rw [left, common_rate]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have mono : σ.S ^ 185 ≤ σ.S ^ 200 := pow_le_pow_right₀ hs (by norm_num)
  linarith only [mono, pow_nonneg spos.le 200,
    mul_le_mul_of_nonneg_right σ.hS (pow_nonneg spos.le 200)]

/-- Compare terms at one-channel scale. -/
private theorem net_rate :
    3 - σ.S ^ 185 / 2 + (1002 * σ.S ^ 160 + σ.S ^ 180) + σ.S ^ 25 ≤ -(σ.S ^ 180) := by
  have hs := σ.one_le_S
  have mono (i j : ℕ) (h : i ≤ j) : σ.S ^ i ≤ σ.S ^ j := pow_le_pow_right₀ hs h
  linarith only [mono 0 180 (by norm_num), mono 25 180 (by norm_num),
    mono 160 180 (by norm_num), mono 181 185 (by norm_num),
    mul_le_mul_of_nonneg_right σ.hS (pow_nonneg (zero_le_one.trans hs) 180)]

private theorem net :
    adjust σ + σ.scene.t * vertical σ + log 2 + σ.scene.g * (σ.n * σ.S ^ 5)
    ≤ -(σ.n * σ.S ^ 180) := by
  have short_side :
      σ.scene.t * vertical σ = σ.n * (1002 * σ.S ^ 160 + σ.S ^ 180) := by
    have hs := σ.S_pos
    change (1 / σ.S ^ 40) * vertical σ = _
    unfold vertical labelCost Scale.B Scale.cmask
    field_simp
    ring
  rw [adjust, common_rate, short_side, show σ.scene.g = σ.S ^ 20 from rfl]
  have hn : (1 : ℝ) ≤ σ.n := by exact_mod_cast σ.hn
  linarith only [hn, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_le_mul_of_nonneg_left (net_rate σ) (Nat.cast_nonneg σ.n)]

/-- Net comparison including packet aspect loss and full leg costs. -/
private theorem budget (x : ℝ) {b v : ℝ} (haspect : v ≤ σ.n * σ.S ^ 5 + b) :
    adjust σ + (x + b) + σ.scene.t * vertical σ + log 2 + (b + σ.scene.g * v) ≤
      dist σ.scene.L σ.scene.M * x + dist σ.scene.A σ.scene.T * b - σ.n * σ.S ^ 180 := by
  rw [σ.scene.dist_LM, σ.scene.dist_AT]
  linarith only [net σ, mul_le_mul_of_nonneg_left haspect (zero_le_one.trans σ.scene.gone)]

variable {σ} {K : Type} [Field K] [NumberField K] (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)

private abbrev stack :=
  tailTensor σ.beta d.minus d.plus (fun i j => Transport.red p (d.R i j))
    r.Fminus r.Fplus

private theorem horizontal_rank (hN : σ.N ≤ exp (labelCost σ)) :
    (hcut (stack d r)).rank ≤
      exp (adjust σ + (log (card d.DN) + log (card (Fin σ.n → r.B)))) := by
  have hlabels : card (Fin σ.N) * exp (thresh σ * (-σ.kappa * σ.B)) ≤
      exp (thresh σ * (-σ.lam * σ.B)) := by
    refine le_trans (mul_le_mul_of_nonneg_right (by simpa using hN :
      (card (Fin σ.N) : ℝ) ≤ exp (labelCost σ)) (Real.exp_pos _).le) ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (rate_with_labels σ)
  have hlam : -σ.lam * σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr σ.lam_pos.le) σ.B_pos.le
  have hkappa : -σ.kappa * σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr σ.kappa_pos.le) σ.B_pos.le
  have hthresh : 2 * thresh σ ≤ σ.beta * σ.n := by rw [thresh]; exact le_of_eq (by ring)
  have rank_bound := rank_hcut_tail σ.beta d.minus d.plus
    (fun i j => Transport.red p (d.R i j)) r.Fminus r.Fplus hlam hkappa hthresh hlabels r.split
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  simpa only [stack, adjust, OAI.NumberTheory.Transcendence.MatrixApprox.LowRank, Data.DN,
    Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, mul_pow]
    using rank_bound

private theorem vertical_rank (hN : σ.N ≤ exp (labelCost σ)) :
    (vcut (stack d r)).rank ≤ exp (vertical σ) := by
  unfold stack
  refine le_trans (rank_vcut_tail ..) ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow, vertical, Real.exp_add, Real.exp_nat_mul]
  gcongr
  · exact Real.le_exp_of_log_le d.size_minus
  · exact Real.le_exp_of_log_le d.size_plus

private theorem aspect :
    log (card (Fin σ.n → r.V)) ≤ σ.n * σ.S ^ 5 + log (card (Fin σ.n → r.B)) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_add]
  exact mul_le_mul_of_nonneg_left r.aspect (Nat.cast_nonneg _)

/-- The tail-saving interface of Section 12.1. -/
public theorem tailSpec : TailSpec := by
  intro K _ _ σ d p _ r R w n mid hw hn
  have ht : 0 ≤ σ.scene.t :=
    one_div_nonneg.mpr (pow_nonneg σ.S_pos.le _)
  have hN : σ.N ≤ exp (labelCost σ) := Real.le_exp_of_log_le σ.log_N_le
  exact (R.cheap_rectangle σ.scene ht mid hw hn
    (horizontal_rank d r hN) (vertical_rank d r hN)).mono
    (budget σ _ (aspect d r))

end OAI.NumberTheory.ABC.Cost
