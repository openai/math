module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Leaf

/-! Rectangular and seam primitives on the scalar side of the finite test. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry

open FIN CMP Studio
open scoped NNReal

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

structure Tablet (R : Type) [Ring R] where
  M : ℕ → Ob R
  X : ∀ n, Panel K → Submodule R (M n)
  j : ∀ n, Joint K (M n)
  down : ∀ {m n : ℕ}, m ≤ n → M n →ₗ[R] M m


end OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry
