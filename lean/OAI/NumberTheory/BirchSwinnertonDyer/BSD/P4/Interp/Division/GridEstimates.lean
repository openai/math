module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.GridCriteria
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Division.Travel


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common

namespace BSD.P4.Interp.Division

theorem exists_coupling {T : Tower} {G : GS ℚ} [G.IsSemiAV] (D : Division T G)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ G.betti)
    (S U V : DivTable T) (B : ℝ) :
    ∃ C ≥ 1, D.Coupling b S U V B C := by
  exact coupling_impl D b S U V B

end BSD.P4.Interp.Division

end OAI.NumberTheory.BirchSwinnertonDyer
