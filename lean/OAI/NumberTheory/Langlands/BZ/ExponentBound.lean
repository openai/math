module

public import OAI.NumberTheory.Langlands.BZ.Blocks
public import OAI.NumberTheory.Langlands.Uniformizer

/-!
# Jacquet exponent bound from blocks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Polynomial

class ExponentBound (K : Type) [NontriviallyNormedField K] : Prop where
  aeval_jacquet_bound [LocalFld K] [IsUltrametricDist K] {n : ℕ}
      (a b : ℕ) (h : a + b = n) {π : SmRep (MGL n K)} (hπ : π.Irred)
      (c : ℝ) (hc : ∀ s ∈ (Irr.ofRep π).blocks, c ≤ s.exp) :
    ∃ p : ℂ[X], p.Monic ∧
      aeval ((jacquet a b h π).ρ (MGL.scalar (Fin a) (uniformizer K), 1)) p = 0 ∧
      ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ (resCard K : ℝ) ^ (-c * a)

abbrev AllExponentBound : Prop := ∀ (K : Type) [NontriviallyNormedField K], ExponentBound K

export ExponentBound (aeval_jacquet_bound)

end OAI.NumberTheory.Langlands.BZ
