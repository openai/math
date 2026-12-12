module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.HelperAndTargetStacks
public import OAI.NumberTheory.ABC.Cost.Tail
public import OAI.NumberTheory.ABC.Cost.UpperDefs
import all OAI.NumberTheory.ABC.Cost.TailResult

/-!
# Price bound for the stacked transport errors

The split condition gives horizontal and vertical rank bounds. The rectangle
lemma converts these into a price bound on the high-discrepancy terms. The
numerical estimates are from `OAI.NumberTheory.ABC.Cost.TailResult`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.Residue

open OAI.NumberTheory.ABC Cost OAI.NumberTheory.Transcendence.Tensor
open Fintype (card)
open Real (log exp)

variable {P : ProbeParameters} {T : ℕ} {d : Stage P T}
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)

private abbrev errorStack :=
  tailTensor P.σ.beta d.minus d.plus (fun i j => Transport.red p (d.R i j))
    r.Fminus r.Fplus

private theorem horizontal_rank (hN : P.σ.N ≤ exp (labelCost P.σ)) :
    (hcut (errorStack r)).rank ≤
      exp (adjust P.σ + (log (card d.DN) + log (card (Fin P.σ.n → r.B)))) := by
  have hlabels : card (Fin P.σ.N) * exp (thresh P.σ * (-P.σ.kappa * P.σ.B)) ≤
      exp (thresh P.σ * (-P.σ.lam * P.σ.B)) := by
    refine le_trans (mul_le_mul_of_nonneg_right (by simpa using hN :
      (card (Fin P.σ.N) : ℝ) ≤ exp (labelCost P.σ)) (Real.exp_pos _).le) ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (rate_with_labels P.σ)
  have hlam : -P.σ.lam * P.σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.σ.lam_pos.le) P.σ.B_pos.le
  have hkappa : -P.σ.kappa * P.σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.σ.kappa_pos.le) P.σ.B_pos.le
  have hthresh : 2 * thresh P.σ ≤ P.σ.beta * P.σ.n := by rw [thresh]; exact le_of_eq (by ring)
  have rank_bound := rank_hcut_tail P.σ.beta d.minus d.plus
    (fun i j => Transport.red p (d.R i j)) r.Fminus r.Fplus hlam hkappa hthresh hlabels r.split
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  simpa only [errorStack, adjust, OAI.NumberTheory.Transcendence.MatrixApprox.LowRank, DN,
    Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, mul_pow]
    using rank_bound

private theorem vertical_rank (hN : P.σ.N ≤ exp (labelCost P.σ)) :
    (vcut (errorStack r)).rank ≤ exp (vertical P.σ) := by
  unfold errorStack
  refine le_trans (rank_vcut_tail ..) ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow, vertical, Real.exp_add, Real.exp_nat_mul]
  gcongr
  · exact Real.le_exp_of_log_le d.size_minus
  · exact Real.le_exp_of_log_le d.size_plus

public theorem aspect_multi :
    log (card (Fin P.σ.n → r.V)) ≤ P.σ.n * P.σ.S ^ 5 + log (card (Fin P.σ.n → r.B)) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_add]
  exact mul_le_mul_of_nonneg_left r.aspect (Nat.cast_nonneg _)

/-- Price of the stack of high-discrepancy terms, before restoring
masks and probes. -/
public theorem tail_bound (R : UpperPrice (ZMod p)) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w)
    (hn : Nat.card (TailIdx P.σ.n (Fin P.σ.N) d.D r.B r.V) ≤ n) :
    R.Cheap
      ((Layout.atom P.σ.scene.A _).prod
        ((Layout.atom P.σ.scene.L _).prod
          ((Layout.atom P.σ.scene.M _).prod (.atom P.σ.scene.T _))))
      (tailTensor P.σ.beta d.minus d.plus (fun i j => Transport.red p (d.R i j))
        r.Fminus r.Fplus)
      (dist P.σ.scene.L P.σ.scene.M * log (card d.DN) +
        dist P.σ.scene.A P.σ.scene.T * log (card (Fin P.σ.n → r.B)) - P.σ.n * P.σ.S ^ 180) := by
  have ht : 0 ≤ P.σ.scene.t :=
    one_div_nonneg.mpr (pow_nonneg P.σ.S_pos.le _)
  have hN : P.σ.N ≤ exp (labelCost P.σ) := Real.le_exp_of_log_le P.σ.log_N_le
  exact (R.cheap_rectangle P.σ.scene ht mid hw hn
    (horizontal_rank r hN) (vertical_rank r hN)).mono
    (budget P.σ _ (aspect_multi r))

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.Residue
