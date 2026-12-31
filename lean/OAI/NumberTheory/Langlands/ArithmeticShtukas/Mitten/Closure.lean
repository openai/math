module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Thaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Hearth
import OAI.NumberTheory.Langlands.RotorKit
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.SpringClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PeriodClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PrintingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.GroundClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.PrintedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SprintClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Closure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SundayClosure

/-!
# Chief activation
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten

open LatticeModifications

theorem thawKit : ThawKit := by
  exact @thaw sundayKit Lander.groundKit Lander.printedKit sprintKit semiRotorKit
    Custodian.printingKit Custodian.periodKit Pillar.springKit Lander.landerKit

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
