module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.BPencil
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Oracle
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Extraction
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Laws
public import OAI.NumberTheory.Langlands.SeparatingFlags
public import OAI.NumberTheory.Langlands.TensorMeasured

/-!
# Calibration API

Internal step toward Paper 2 alignment results.
See `CalibrationTheory.Closure` (not imported here, closure layer) for proof depending
on other component APIs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac

open Entangle Var

variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]

/-- Arbitrarily large strong examples in the quantitative raw form for
the Entangle API. The flag and resources may all depend on ε and n₀,
but K is uniform. Includes provenance and rationality of B wires. -/
def Seeds (κ : Fin 2 → ℝ) (Pro : Provenance C) : Prop :=
  ∃ K ≥ 1, ∀ ε : ℝ, 0 < ε → ∀ n₀ : ℕ,
    ∃ n ≥ n₀, ∃ R : RawBase C, R.Raw κ K n ε ∧ Pro R.P ∧ RatWire R.wire

class CalibrationTheory : Prop where
  seeds
    {M : ModeAlg} {N C : Ac.{0}}
    [Abel N] [Measured N] [LengthComplete N] [Tensor N] [TensorMeasured N] [QLinear N]
    [Abel C] [Measured C] [LengthComplete C] [Tensor C] [TensorMeasured C] [QLinear C]
    {S : Stage M N C} {O : Oracle S} {κ : Fin 2 → ℝ} {Pro : Provenance C} :
      Separating N → S.Laws → O.Valid → BPencil S κ Pro → Seeds κ Pro
