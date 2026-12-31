module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Visa
import OAI.NumberTheory.Langlands.BlochKato.World.Booth.PassportReady
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.SectionClosure
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.BlochKato.World.Booth.LampsClosure
import OAI.NumberTheory.Langlands.BlochKato.TransverseClosure
import OAI.NumberTheory.Langlands.BlochKato.World.Booth.PastureClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DivisorTheoryClosure
import OAI.NumberTheory.Langlands.LMS.JClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.CrossClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PricingClosure
import OAI.NumberTheory.Langlands.BlochKato.Motif.PricingClosure
import OAI.NumberTheory.Langlands.BlochKato.Square.GeometryClosure
import OAI.NumberTheory.Langlands.BlochKato.Square.FreshClosure
import OAI.NumberTheory.Langlands.BlochKato.Convolution.Proof
import OAI.NumberTheory.Langlands.BlochKato.ReplicationClosure
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepAPI.SweepClosure
import OAI.NumberTheory.Langlands.BlochKato.World.Booth.WaterClosure
import OAI.NumberTheory.Langlands.BlochKato.World.Booth.ClusterClosure
import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SparkClosure
import OAI.NumberTheory.Langlands.BlochKato.World.SalvageClosure
import OAI.NumberTheory.Langlands.BlochKato.Kit.LeastClosure
import OAI.NumberTheory.Langlands.BlochKato.Kit.AssemblyClosure
import OAI.NumberTheory.Langlands.BlochKato.Kit.EraseClosure

/-!
Closure point for descent (`Passport`).
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticIntersections

public theorem World.Booth.passportAll :
    World.Booth.Visa ∧ World.Booth.Passport := by
  have := World.Booth.lampsAPI
  have := transverseAPI
  have := World.Booth.pastureAPI
  have := Packet.divisorTheory
  have := LMS.jTheory.{0}
  have := Packet.Mega.haveCross
  have := Packet.stabilization
  have := Motif.pricing
  have := Square.geometryClosed
  have := Square.freshClosed
  have := Convolution.theory
  have := stabilizeAPI
  have := Section.Fam.SweepAPI.proved
  have := World.Booth.waterAPI
  have := World.Booth.clusterAPI
  have := World.Booth.sparkAPI
  have := World.salvageAPI
  have := Kit.leastAPI
  have := Kit.assemblyAPI
  have := Kit.eraseAPI
  open scoped Section.Closed in exact World.Booth.passportReady

end OAI.NumberTheory.Langlands.BlochKato
