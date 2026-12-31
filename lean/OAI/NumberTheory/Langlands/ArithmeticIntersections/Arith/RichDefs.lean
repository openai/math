module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichSlice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Radix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagNRet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Sep

/-!
# Rich arithmetic

Uniform supply assumptions and neutral diagonal return; designed to apply
to the based part as well as to full arithmetic.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

structure Supports (R : Arith) (D : ℝ → ℕ) : Prop where
  full : R.Full
  trim : R.Trimmed
  radix : Nonempty R.Radix
  lengths : AllLengths R.N
  sep : R.SeparatesAbove D

class Rich (R : Arith) : Prop extends R.Full, R.Trimmed where
  lengths : AllLengths R.N
  radix : Nonempty R.Radix
  sep : ∃ D, R.SeparatesAbove D
  nRet : R.DiagNRet

attribute [instance 50] Rich.lengths Rich.nRet

class Ready (R : Arith) : Prop extends R.Rich, R.Basy

class HRich (R : Arith) : Prop extends R.Ready where
  model : ∃ (S : Arith) (_ : S.Rich), DiagRet S ∧ R = S.based

variable {D : ℝ → ℕ}

theorem Rich.supports [R.Rich] : ∃ D, R.Supports D := by
  obtain ⟨D,h⟩ := Rich.sep (R := R)
  exact ⟨D, inferInstance, inferInstance, Rich.radix, Rich.lengths, h⟩

theorem Supports.rich (h : R.Supports D) [R.NeutralTensor] (e : R.DiagNRet) :
    R.Rich :=
  @Rich.mk _ h.full h.trim h.lengths h.radix ⟨D, h.sep⟩ e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
