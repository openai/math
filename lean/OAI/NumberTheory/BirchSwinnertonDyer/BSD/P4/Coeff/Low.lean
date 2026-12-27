module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.KIso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coefficient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV

/-!
The low geometric alphabet; see HeightAccess.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

/-- Effective in the minuscule sense, and integrally isomorphic over
the Gaussian field to a split 1-motive system (constant lattice,
split torus; the extensions need not split). -/
def Coeff.IsLow (_A : Coeff) : Prop := by
  exact _A.Effective ∧ ∃ (Y : Common.GS ℚ) (a : Shape) (M : Common.OneMotive Y a),
    Y.IsSplitSemiAV ∧ Nonempty (_A.KIso M.cof)

theorem Coeff.IsLow.effective {A : Coeff} (h : A.IsLow) : A.Effective := by
  exact h.1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
