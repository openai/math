module

public import OAI.NumberTheory.Langlands.Bose.Nu
public import OAI.NumberTheory.Langlands.Bose.Space
public import OAI.NumberTheory.Langlands.Bose.Liquid

/-!
# The Bose measures for Paper VII in three dimensions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open _root_.MeasureTheory

/-- Limit measure in three dimensions. -/
def liquid3 : Measure Space :=
  volume.withDensity fun x => ENNReal.ofReal (kernel3 ‖x‖)

/-- Bose measure at depth b>0. -/
abbrev beta (b : ℝ) : Measure Space := nu Space b

end OAI.NumberTheory.Langlands.Bose
