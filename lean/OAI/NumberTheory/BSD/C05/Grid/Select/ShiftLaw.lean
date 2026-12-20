module
public import OAI.NumberTheory.BSD.C04.Herm.Defs
public import OAI.NumberTheory.BSD.C05.Grid.Select.FinProb
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Matrix Topology

namespace OAI.NumberTheory.BSD.C05
universe u

/-- One stage with two distributions of pairs of forms. -/
structure ShiftStage (ι : Type) where
  P : Bool → FinProb.{u}
  g (b : Bool) : (P b).Ω → Bool → Herm ι ℝ

variable {ι : Type}

namespace ShiftStage

/-- Difference in expectation, step minus lane. -/
def diff (s : ShiftStage.{u} ι) (test : (Bool → Herm ι ℝ) → ℝ) : ℝ :=
  (s.P true).E (fun w => test (s.g true w)) -
    (s.P false).E (fun w => test (s.g false w))

end ShiftStage

variable [Fintype ι]

/-- Asymptotic shift relations. The constants β, C are to be common across dimensions. -/
structure ShiftLaw (s : ℕ → ShiftStage.{u} ι) (β C : ℝ) : Prop where
  moment (b c : Bool) (i j : ι) (k : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ n in atTop, ((s n).P b).E (fun w => |(s n).g b w c i j| ^ k) ≤ (C * k) ^ k
  ortho (m n : ℕ) (v : Fin m → ι → ℝ) (w : Fin n → ι → ℝ)
      (h : ∀ i j, v i ⬝ᵥ w j = 0)
      (φ : ℝ → ℝ) (hl : LipschitzWith 1 φ) (hb : ∀ x, |φ x| ≤ 1) :
    Tendsto (fun n => (s n).diff (fun g => φ (
      (∑ i, (g false).quad (v i)) + ∑ j, (g true).quad (w j))))
      atTop (𝓝 0)
  mixed (v w : ι → ℝ) :
    Tendsto (fun n => (s n).diff (fun g => (g false).quad v * (g true).quad w))
      atTop (𝓝 (β * (v ⬝ᵥ w) ^ 2))

end OAI.NumberTheory.BSD.C05
