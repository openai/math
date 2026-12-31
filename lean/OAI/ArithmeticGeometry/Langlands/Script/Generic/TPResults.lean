module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.TPAPI
public import OAI.NumberTheory.Langlands.ED.Code.Infinite
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Witness
import OAI.ArithmeticGeometry.Langlands.Script.Generic.UniExists
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Read.CutRead
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Cut.UniformLength

/-!
# Generic displacement results
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands.ED Torsion Code

theorem results [Division] [TorsionData] [Phases]
    [Division.Laws] [TorsionLaws] [PhaseLaws] [UnaryLaws] [InfiniteLaws] : Results where
  params := uni_exists
  cut x := Read.cut x
  length := Cut.uniform_length
  witness pos _ _ _ _ A l uni cut samples _ he := witness A l pos uni cut samples he

end OAI.ArithmeticGeometry.Langlands.Script.Generic
