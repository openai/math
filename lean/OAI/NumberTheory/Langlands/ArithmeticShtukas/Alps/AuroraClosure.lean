module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.AuroraKit.Aurora
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Freeze
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SundayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SprintClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.CloseVacuum

/-! Closure wiring for the thermal policy. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications

theorem auroraKit : AuroraKit := by
  exact @auroraRelative cableKit sundayKit sprintKit
    Dust.chartKit Supply.Vacuum.SlimKit.proved

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
