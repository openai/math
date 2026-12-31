module

public import OAI.NumberTheory.Langlands.FinPlace.Relative
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-! Discriminant bound interface, also used with sharp Chebotarev. -/

@[expose] public section

noncomputable section
open NumberField Real Module

namespace OAI.NumberTheory.Langlands

variable (K : Type) [Field K] [NumberField K]

/-- Unramified outside `s` and infinity. -/
def UnramifiedOutside (s : Finset Nat.Primes) : Prop :=
  ∀ v : FinPlace ℚ, v.p ∉ s → v.Unram K

namespace PNT

/-- Logarithmic root discriminant. -/
def logRD : ℝ := log |(discr K : ℝ)| / finrank ℚ K

lemma logRD_nonneg : 0 ≤ logRD K := by
  unfold logRD
  apply div_nonneg (log_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast Int.add_one_le_of_lt (abs_pos.mpr (discr_ne_zero K))

class DiscBound : Prop where
  upper {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {s : Finset Nat.Primes}
    (h : UnramifiedOutside K s) :
    logRD K ≤ log (finrank ℚ K) + ∑ p ∈ s, log (p : ℕ)
  mono {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (f : K →+* L) :
    logRD K ≤ logRD L

end OAI.NumberTheory.Langlands.PNT
