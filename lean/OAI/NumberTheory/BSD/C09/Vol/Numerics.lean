module

public import OAI.NumberTheory.BSD.C09.Vol.Edges
public import OAI.NumberTheory.BSD.C09.Wave.Def

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C09

abbrev WGraph (ι : Type) := Edges ι WaveSum

/-- Numerical data. `vol` uses effective widths (zero volume if nonpositive). -/
structure Numerics where
  a : ℕ
  pos : 0 < a
  C : ℝ
  C_nonneg : 0 ≤ C
  vol {ι : Type} [Fintype ι] : WGraph ι → (ι → ℝ) → ℝ

instance : EdgeMass WaveSum where
  val := WaveSum.mass
  nonneg := WaveSum.mass_nonneg
  zero := WaveSum.mass_zero
  add := WaveSum.mass_add

@[simp] theorem EdgeMass.val_wave (p : WaveSum) : EdgeMass.val p = p.mass := rfl

theorem Numerics.a_pos (N : Numerics) : (0 : ℝ) < N.a :=
  Nat.cast_pos.mpr N.pos

end OAI.NumberTheory.BSD.C09
