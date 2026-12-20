module
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Prepared
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Turn
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Bridge
public import OAI.NumberTheory.BSD.RADCOM.ST.Trace

/-!
# Crossing and rebase services

For crossing we work with systems on the whole compact phase
group before any rotation.

For rebase we are given a coset gauge into a smaller group.
The output includes recalibrated markers; it has the relabelled
phase systems up to neutral spectators.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseV

structure CalibrationInput {T : Tower} {W : Coh} [W.Coords]
    (P : GoodSet) (Y : Tests T W.N) (K : ℝ) : Prop where
  primes : ∀ h : Color, ∀ p ∈ P, (h.curve T.E).Good p
  good : Y.Good
  nonneg : 0 ≤ K

class CrossingTheory [EvalTheory] : Prop where
  rotation {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.TorComplete] [W.Scaled]
    {P : GoodSet} [W.RRegular P] {Y : Tests T W.N} {K : ℝ}
    (h : CalibrationInput P Y K)
    (hs : ∀ ⦃y⦄, Axes y → ∃ v : PhaseV T W P ⊤, v.Prepared y K Y) :
    ∃ R : Rotation (W.evalBase P) ⊤, R.Trace T.E.tr ∧
      ∀ ⦃y⦄, Axes y → ∀ ⦃v : PhaseV T W P ⊤⦄, v.Prepared y K Y →
        ∀ ⦃A : HMat ℕ⦄, A.DP y → (v.phase A).Transport R

class RebaseTheory : Prop where
  rebase {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.Dense] [W.Trimmed] [W.Monster] [W.TorComplete] [W.Scaled]
    {P : GoodSet} [W.RRegular P] {Y : Tests T W.N} {K : ℝ}
    (h : CalibrationInput P Y K)
    ⦃y⦄ (hy : Axes y) ⦃v : PhaseV T W P ⊤⦄ (hv : v.Prepared y K Y)
    ⦃G⦄ (s : CosetGauge ⊤ G)
    (ht : ∀ ⦃A : HMat ℕ⦄, A.DP y → (v.phase A).HasTurns s) :
    ∃ v' : PhaseV T W P G, v'.toVMark.Valid y 1 K ∧ v'.Masks y ∧ v'.Calibration Y y 1 ∧
      (∀ ⦃A : HMat ℕ⦄, A.DP y → ∃ M, W.Neutral M ∧ 0 < W.r M ∧
        v'.phase A = ((v.phase A).relabel s.relabel).right M)

end OAI.NumberTheory.BSD.RADCOM.PhaseV
