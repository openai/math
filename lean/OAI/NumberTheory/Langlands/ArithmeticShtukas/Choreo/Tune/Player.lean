module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Tune
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo

/-!
# Thermal-player syntax

The same thresholds are to be used on a route as in the low earning tests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo

open LatticeModifications Mountain

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

namespace Tune

variable (g : Tune l a) (X : g.pair.fx → ℚ) (Y : g.pair.fy → ℚ) (d : ℕ)

abbrev thermo : Thermo g.pair := ⟨⟨X, g.left⟩, ⟨Y, g.right⟩, d, g.card⟩

lemma bound_threshold (j : ℚ) :
    (g.strait j).bound = ((g.thermo X Y d).threshold j : ℝ) := (Rat.cast_mul _ _).symm

end Tune
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
