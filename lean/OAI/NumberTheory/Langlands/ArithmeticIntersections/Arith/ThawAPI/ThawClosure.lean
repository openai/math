module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ThawAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Fabric
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Double.Theorem
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.DeformClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Walk.Selection
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PowerAPI.PowerClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProvisionAPI.ProvisionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TileAPI.TileClosure
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.Law.EnvelopeClosure
import OAI.NumberTheory.Langlands.Law.JoinClosure
import OAI.CategoryTheory.Langlands.Closure
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Answer
import OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid
import OAI.NumberTheory.Langlands.LatticeModifications.Walk.TreePressure
import OAI.NumberTheory.Langlands.SignChain

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands LatticeModifications

public theorem ThawAPI.proved : ThawAPI := by
  have := exRegAPI
  have := PowerAPI.proved
  have := TileAPI.proved
  have := ProvisionAPI.proved
  have := Lifting.deformationAPI
  have := Lifting.Double.amplification
  have := Law.signAPI.{0}
  have slot := @Lifting.slot_answer _ Walk.pointerGrid Walk.pointerBound
  refine Lifting.thaw Walk.selectStationary ?_ slot
  intro R _
  have := Rich.allLengthsRat R
  exact @Law.JoinAPI.join _ R.RatCat _ _ _ _ _ _ (Rich.hasSeedRat R)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
