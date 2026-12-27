module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Box
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Wind.Wind
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Wire.Wire

/-!
# Unpacking absolute coordinates onto one bead
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
open _root_.CategoryTheory CategoryTheory Module Common P4 Graph
open scoped _root_.Matrix ComplexConjugate

variable {C : Context} (B : Bead C)
variable (Y : GS ℚ) [Y.IsSplitSemiAV] {ι : Type} [Fintype ι]
variable (b : Basis ι ℚ Y.Lie)

lemma exists_coiled : ∃ c, Coiled B c := by
  exact Wind.exists_c B

lemma exists_rimmed : ∃ r, Rimmed B Y b r := by
  exact Wire.exists_rim B Y b

def coil : (B.D double 2).rational ≅ (B.S 2).rational := (exists_coiled B).choose

lemma coiled : Coiled B (coil B) := (exists_coiled B).choose_spec

def rim (b : Basis ι ℚ Y.Lie) : Fixture ι (B.S 1).rational (B.J Y.primary).rational :=
  (exists_rimmed B Y b).choose

lemma rimmed : Rimmed B Y b (rim B Y b) := (exists_rimmed B Y b).choose_spec

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
