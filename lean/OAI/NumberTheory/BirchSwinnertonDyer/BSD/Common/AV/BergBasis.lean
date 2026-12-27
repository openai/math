module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Mark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KummerCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Bloch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Static

/-!
# Lie basis for the Selmer volume
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

variable (A : AV ℚ) [A.BlochSetup]

def selBasis (p : Nat.Primes) : Module.Basis A.MarkIdx ℚ_[p] (A.G.cof.tangent p) :=
  (A.basisGOver ℚ_[p]).map (A.G.cofLieChart p).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
