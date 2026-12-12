module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ReturnData
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Tier

/-!
# Opposite packets goal

For use in §M4.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard

/-- Goal: for scalar z not of poly cost, find superpoly scale k with
packets approaching both signs of z, over any field of subpower degree
(containing i). -/
def Opposite : Prop :=
  ∀ᵂ M, ∀ {u : ★ ℝ}, Huge u → ∀ {z : ★ ℂ}, ¬ PolyCost u z →
    ∃ k η r : ★ ℝ,
      Huge k ∧ Subpower k u ∧
      Limited η ∧ st η ∈ Set.Ioo 0 1 ∧
      (∀ n : ℕ, r ≤ sExp (-((n : ★ ℝ)*k))) ∧
      sExp (-(sSqrt k)) ≤ cnorm z ∧ cnorm z ≤ sExp (sSqrt k) ∧
      ∀ E : ★ (IntermediateField ℚ ℂ),
        ☆(FiniteDimensional ℚ E) → ☆(Complex.I ∈ E) →
        Subpower k ☆(Module.finrank ℚ E : ℝ) →
        ☆(OppositeSupply E z k η r)

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
