module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.JetLaw.Flying
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Airborne
import OAI.NumberTheory.Langlands.LatticeModifications.Fly
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.SceneMotor
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Knot.KnotTools
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof
import OAI.CategoryTheory.Langlands.DenseClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.Domestic

/-! # Closure of glossy switching -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open CategoryTheory.Langlands
open LatticeModifications PIT

public theorem jetLaw : JetLaw := by
  have := actionRealization.{0}
  have := haveCastLaw
  have := Knot.tools
  have := Rollout.tools
  have := flywheelFactory
  have := charterLaw
  exact { gloss := fun h v w => Arena.airborne (fun c => c.airmail) w h v }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
