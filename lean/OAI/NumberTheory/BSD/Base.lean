module

public import OAI.NumberTheory.ShaFiniteness.Green.Amb
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Algebraic.Cardinality

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

/-- Algebraic numbers, in ℂ. -/
abbrev Kalg : Type := ↥ShaFiniteness.alg

instance : IsAlgClosure ℚ Kalg := algebraicClosure.isAlgClosure ℚ ℂ
instance : IsAlgClosed Kalg := IsAlgClosure.isAlgClosed ℚ

open Cardinal in
instance : Countable Kalg := mk_le_aleph0_iff.mp <| by
  simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ Kalg

end OAI.NumberTheory.BSD
