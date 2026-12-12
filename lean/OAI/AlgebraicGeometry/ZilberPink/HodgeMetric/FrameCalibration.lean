module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.LocalCondition

/-!
# Calibrating Hodge frames and the polarization
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]
open OAI.NumberTheory.Transcendence.MumfordTate.Spec Pairing

private lemma restore (D : GL n ℂ) (Q R : Mat n)
    (q : ‖Q‖ = 1) (r : ‖R‖ = 1) (h : D.valᴴ * Q * D.val = R) :
    both D ≤ Fintype.card n * (‖D⁻¹.val‖ * ‖D.val‖) := by
  have key (D : GL n ℂ) (Q R : Mat n)
      (q : ‖Q‖ = 1) (r : ‖R‖ = 1) (h : D.valᴴ * Q * D.val = R) :
      1 ≤ Fintype.card n * ‖D.val‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,← r,← h]
    refine (debit ..).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (debit ..) (norm_nonneg _)) (by positivity)).trans_eq ?_)
    rw [norm_conjTranspose,q]
    ring
  have e : D⁻¹.valᴴ * R * D⁻¹.val = Q := by
    rw [← h,← mul_assoc _ _ D.val,← mul_assoc,← conjTranspose_mul, Units.mul_inv,
      conjTranspose_one,one_mul,mul_assoc,Units.mul_inv,mul_one]
  rw [both,← mul_assoc]
  refine max_le (le_mul_of_one_le_left (norm_nonneg _) (key _ _ _ r q e)) ?_
  rw [mul_right_comm]
  exact le_mul_of_one_le_left (norm_nonneg _) (key _ _ _ q r h)

private lemma sign_le (p : n → ℤ) : ‖OAI.NumberTheory.Transcendence.IteratedPeriods.standardPairingMatrix p‖ ≤ 1 :=
  (norm_le_iff zero_le_one).mpr fun i j => by
    rw [OAI.NumberTheory.Transcendence.IteratedPeriods.standardPairingMatrix, diagonal_apply]
    split <;> simp [norm_zpow]

private lemma sign_eq [Nonempty n] (p : n → ℤ) : ‖OAI.NumberTheory.Transcendence.IteratedPeriods.standardPairingMatrix p‖ = 1 := by
  obtain ⟨i⟩ := (inferInstance : Nonempty n)
  refine (sign_le p).antisymm ?_
  simpa [OAI.NumberTheory.Transcendence.IteratedPeriods.standardPairingMatrix,norm_zpow] using
    (OAI.NumberTheory.Transcendence.IteratedPeriods.standardPairingMatrix p).norm_entry_le_entrywise_sup_norm (i := i) (j := i)

private lemma conj_inv (D : GL n ℂ) (Q R : Mat n) (rr : R * R = 1)
    (h : D.valᴴ * Q * D.val = R) :
    Q⁻¹ = D.val * R * D.valᴴ := by
  apply inv_eq_left_inv
  apply D.isUnit.mul_right_cancel
  rw [mul_assoc _ D.valᴴ, mul_assoc, h, mul_assoc,rr, mul_one, one_mul]

namespace UniformPeriod

open FlagGeneration.GrowthBounds _root_.Topology Filter
open Groups (FI)

variable [Tangent.Current]
variable {n : ℕ → FI} {b : NearbyMark B} {V : ∀ m, PeriodVariation B (n m)}
variable {c : ∀ m, BoundaryVariation b (V m)} {G : VariationBase B}
variable (h : UniformPeriod G c)
include h

private lemma cp_frame : BoundExists fun t =>
    ∀ m p (D : GL (n m) ℂ), OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame (V m).vine.pair ((V m).F G.cp) p D.val →
      WithinBound ⟨m,.two⟩ D t := by
  start_ticket
  intro m p D d
  apply WithinBound.split (Nonempty (n m))
  · intro hn
    exact ((h.rank m).castNat.mul
      (h.cp_condition.pay m D (.inr (.frame d)))).zprice
      (restore D _ _ (normedPair_norm _) (sign_eq p) d.diag)
  · intro e
    exact (⟨fun i => (e ⟨i⟩).elim, fun i => (e ⟨i⟩).elim⟩ : WithinBound ⟨m,.two⟩ D .base)

private lemma cp_exists (m) :
    ∃ (p : n m → ℤ) (D : GL (n m) ℂ), OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame (V m).vine.pair ((V m).F G.cp) p D.val := by
  obtain ⟨p,S,s⟩ := OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.of_positive ((h.good m).vine_anti G.cp).1
  exact ⟨p,s.isUnit.unit,s⟩

theorem polarization : BoundExists fun t =>
    ∀ m, WithinBound ⟨m,.two⟩ ((V m).vine.pair.Q, (V m).vine.pair.Q⁻¹) t := by
  start_ticket
  intro m
  apply WithinBound.pair
  · apply (WithinBound.fixed (x := (1:ℝ))).zbound
    rcases isEmpty_or_nonempty (n m) with e|p
    · rw [Subsingleton.elim (V m).vine.pair.Q 0, norm_zero]; exact zero_le_one
    · exact (normedPair_norm _).le
  · obtain ⟨p,D,d⟩ := h.cp_exists m
    rw [conj_inv D _ _ (OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.standardPairingMatrix_sq p) d.diag]
    have l := (h.cp_frame.pay m p D d).val
    exact .matMul (h.rank m)
      (.matMul (h.rank m) l (WithinBound.fixed.zbound (sign_le p)))
      (l.znorm.zbound (norm_conjTranspose _).le)

theorem read (x) : BoundExists fun t =>
    ∀ m (D : GL (n m) ℂ), Reads (V m).vine.pair ((V m).F x) D →
      WithinBound ⟨m,.two⟩ D t := by
  start_ticket
  intro m D r
  obtain ⟨p,S,s⟩ := h.cp_exists m
  obtain ⟨_,d,l⟩ := (h.point_fare G.cp x).pay m
  rw [← mul_inv_cancel_left S D]
  exact .zgl (h.rank m) (h.cp_frame.pay m p S s)
    ((WithinBound.zexp.pay l.fst).zprice (d.control (.frame s) r))

end UniformPeriod
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
