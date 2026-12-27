module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.IndexDef
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.IndexBasic


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace GS

theorem hasLocalIndex_splitTorus (p : Nat.Primes) (r : ℕ) :
    HasLocalIndex p (splitTorus ℚ_[p] (Fin r))
      (splitTorus.lieBasis ..) (torCountFactor r p) := by
  exact Neron.Impl.index_splitTorus p r

end GS

theorem AV.hasLocalIndex (A : AV ℚ) {ι : Type} [Fintype ι]
    {b : Module.Basis ι ℚ A.Lie} (hb : A.IsNeronBasis b)
    (p : Nat.Primes) :
    GS.HasLocalIndex p (A.locAV p).toGS (A.lieBasisOver ℚ_[p] b)
      (A.countFactor p) := by
  exact Neron.Impl.index_av A hb p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
