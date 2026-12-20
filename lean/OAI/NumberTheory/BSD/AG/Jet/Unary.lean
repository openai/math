module

public import OAI.NumberTheory.ShaFiniteness.Section.Basic

/-!
# Unary vanishing order

Leaf definition / normalization for analytic theta coordinates.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG
open RankCircuits RankCircuits.EC ShaFiniteness

/-- Vanishing order at `P` of a unary theta section of degree `n`. -/
@[expose] def unaryOrder (E : Geo) (n : ℕ) (P : Pt) (f : Pt → ℂ) : ℕ∞ :=
  analyticOrderAt (E.T.trace n 0 (raiseS E 1 n f) P.up) 0

variable {E : Geo} {n : ℕ} {P : Pt} {f : Pt → ℂ}

theorem unaryOrder_eq_zero (hf : f ∈ Sects E 1 n) : unaryOrder E n P f = 0 ↔ f P ≠ 0 := by
  have hs : E.T.Sec n 0 (raiseS E 1 n f) := by
    simpa using mem_Sects.mp hf
  rw [unaryOrder, (hs.hol _).ana.analyticOrderAt_eq_zero]
  simp

end OAI.NumberTheory.BSD.AG
