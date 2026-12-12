module

public import OAI.AlgebraicGeometry.ZilberPink.Lengths.AbsolutePrecision
public import OAI.AlgebraicGeometry.ZilberPink.Lengths.ParameterBounds
public import OAI.AlgebraicGeometry.ZilberPink.Lengths.Detection
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArrayRecoveryProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.FourierRealizationProof
import OAI.NumberTheory.Transcendence.VolumeComparison.MeanEstimateProofs
import OAI.NumberTheory.Transcendence.VolumeComparison.ExpressionTestsProofs

/-!
# ArrayRecovery with absolute tariff

Adapts FourierGates.KioskProof (`ArrayRecovery.of_prerequisites`); this variant can
be used at infinite k in sufficiently good worlds, without any
bound assumption relative to a threshold.

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence
open scoped OAI.Analysis.Harmonic
open PeriodBounds HodgeBounds FourierGates VolumeComparison PriceSelection Concentration Screen

open Nonstandard
open OAI.NumberTheory.Transcendence.Schanuel Presentation Filter
open HodgeEstimate
open scoped OAI.Analysis.Harmonic

def baseCharge (N M : ℕ) (ε : ℝ) : ℝ :=
  postage (overhead N M (2*M)) (((ticks M ε + 1)*2 : ℕ) : ℝ) (allowed M ε / 2)
    * inflation M

def tariff (N : ℕ) (C L ε : ℝ) : ℝ :=
  baseCharge N (bound N (ε/2)) ε * (2 * Screen.count L ε / ratio L C ε)

@[fun_prop] theorem baseCharge_ok :
    Budgeted fun p : ℕ × ℕ × ℝ => baseCharge p.1 p.2.1 p.2.2 := by
  fun_prop (disch := positivity)
    [baseCharge, postage, invoice, swellFactor, allowance, inflation, overhead, format, rows, LatticeExpression.fee]

@[fun_prop] theorem costEstimate_valid :
    Budgeted fun p : ℕ × ℝ × ℝ × ℝ => tariff p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  fun_prop (disch := positivity) [tariff]

private lemma baseCharge_pos (N M : ℕ) {ε : ℝ} (he : 0 < ε) : 0 < baseCharge N M ε :=
  mul_pos (postage_pos (Nat.cast_nonneg _) (half_pos (allowed_pos _ he)))
    (zero_lt_one.trans_le (factor _))

theorem costEstimate_pos (N : ℕ) {C L ε : ℝ} (hc : 0 < C) (hl : 0 < L) (he : 0 < ε) :
    0 < tariff N C L ε :=
  mul_pos (baseCharge_pos _ _ he) <|
    div_pos (mul_pos zero_lt_two (count_pos hl he)) (ratio_pos hl hc he)

/-- One prepared job gives a cheap FourierGates ticket; all successful readings
on it are close to each other. -/
theorem uniform_recovery [InterpolationSystem] {N : ℕ} {C L ε k : ℝ} (hc : 1 ≤ C) (hl : 0 < L) (he : 0 < ε) (hk : 2 ≤ k)
    {K Pkt : Type} [Field K] [NumberField K] (B : PD K Pkt)
    {j : Job K} {n : ℕ} {β X : ℝ}
    (eq : j.S true = k ^ β) (ble : β ≤ 1) (setup : j.Setup k n N X) :
    ∃ t : Ticket B Spin,
      t.Printed (hue Bool) (tariff N C L ε * (k / j.S true) * X / B.δ) ∧
      j.Tight t k n N C L ε := by
    let := zoom
    let := OAI.NumberTheory.Transcendence.VolumeComparison.ExpressionTests.holds
    let := OAI.NumberTheory.Transcendence.VolumeComparison.MeanEstimate.holds
    obtain ⟨w,D,cap⟩ := liftWitness N (half_pos he)
    let M := bound N (ε/2)
    have hp := allowed_pos M he
    have det : Detects .. := detects M w cap.2.1 he
    have hs := shifts_bound M he
    have cal := calendar hl hc he ((by norm_num : (1:ℝ) ≤ 2).trans hk)
    have g := baseCharge_pos N M he
    have g : 0 < post N M (2*M) (shifts M ε) (allowed M ε) := g
    obtain ⟨l,Z,r,liftWitness⟩ := cap.2.2 j hk n setup.toForm
    obtain ⟨a,due⟩ := cal β ble _ (tickLevel hk n 0).R_pos
    rw [← eq] at due
    obtain ⟨p,-,fits⟩ := due.settle B.U B.free
    let c : HodgeEstimate K :=
      ⟨fourierAmplification,N,ε/2,M,w,D,k,hk,n,j,l,Z,r,liftWitness,a.board p,due.speed p⟩
    obtain ⟨b,print⟩ := ticket (c := c) B setup hs hp
    refine ⟨_,print.weaken ?_,tight (echoes hl hc he B _ c β eq ble fits rfl) det he⟩
    obtain ⟨_,mesh⟩ := Filter.Eventually.exists fits
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (setup.rate_nonneg hk)) B.pos.le
    unfold tariff
    rw [mul_assoc _ _ (k/_)]
    refine mul_le_mul_of_nonneg_left (mesh.large.trans_eq ?_) g.le
    ring

end OAI.AlgebraicGeometry.ZilberPink.Lengths
