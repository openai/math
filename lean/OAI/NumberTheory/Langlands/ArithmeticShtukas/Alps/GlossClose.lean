module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.GlossSummons.Gloss
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.AgenClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.CeramicClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.FliesClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Closing
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea

/-!
Closure for GlossSummons.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications

attribute [local instance] jetLaw PIT.openWater PIT.harborCore
attribute [local instance] agenSummons ceramicSummons fliesSummons

theorem glossSummons : GlossSummons := by
  refine ⟨fun _ σ run => ?_⟩
  have manor := AgenSummons.manor run
  exact JetLaw.gloss manor.toGround (CeramicSummons.vitrified σ run)
    (CeramicSummons.ceramic σ run) (FliesSummons.flies run) (manor.writes _).laws le_rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
