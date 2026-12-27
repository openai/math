module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Radical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Coded
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Arith
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Line
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RadicalArithImpl

/-!
# Arithmeticity of radical Taylor expansions
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

theorem Radical.isArith {P : Pencil} (h : P.Radical) : P.IsArith := by
  exact Radical.isArith_impl h

theorem line_radical : line.Radical := by
  intro p
  refine ⟨1, Nat.zero_lt_one, ?_⟩
  rw [pow_one]
  change Option Qbar at p
  cases p with
  | none => exact Or.inr ⟨rfl,rfl⟩
  | some a => exact Or.inl ⟨rfl,a,rfl⟩

theorem line_coded : line.Coded := ⟨Or.inl rfl, rfl⟩

instance : line.IsArith := line_radical.isArith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
