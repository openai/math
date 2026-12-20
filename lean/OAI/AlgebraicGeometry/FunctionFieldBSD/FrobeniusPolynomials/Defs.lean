module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Basic
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
public import Mathlib.Analysis.Complex.Basic

/-!
# Frobenius polynomial, finite fields

Definition-only dependency for the moment formula. We characterize our polynomial by
point counts over extensions. Under `G.Good` over a finite field, we will prove this is
well-defined and is the characteristic polynomial of *geometric* Frobenius on V_ℓ.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Polynomial

variable {k : Type} [Field k] (G : AGp (Sp k))

/-- Characterization by normalized point counts. -/
structure ByCounts (P : ℚ[X]) : Prop where
  monic : P.Monic
  const : P.eval 0 ≠ 0
  bound : ∀ α ∈ P.aroots ℂ, ‖α‖^2 ≤ (Nat.card k : ℝ)⁻¹
  count {d : ℕ} (hd : ∀ x, G.alg.π.rdim x = d)
    {k' : Type} [Field k'] [Finite k'] (i : k →+* k')
    (n : ℕ) (hc : Nat.card k' = Nat.card k ^ n) :
    ((P.aroots ℂ).map (fun α => 1 - α^n)).prod =
      Nat.card (G.pt (Sp.pt i)) / (Nat.card k' : ℂ)^d

/-- Frobenius polynomial (in monic form). -/
def poly : ℚ[X] := Classical.epsilon (ByCounts G)

/-- Frobenius trace. -/
def tr : ℚ := -(poly G).nextCoeff

end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
