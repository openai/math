module

public import OAI.NumberTheory.Langlands.BlochKato.Theater.Project
import OAI.NumberTheory.Langlands.BlochKato.Theater.CapacityClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Light
import OAI.NumberTheory.Langlands.Base.HaveDual
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.SpindleWireAPI.SpindleWireClosure
import OAI.NumberTheory.Langlands.BlochKato.WorldClosure
import OAI.NumberTheory.Langlands.BlochKato.World.BoothClosure
import OAI.NumberTheory.Langlands.BlochKato.World.Booth.LampsClosure
import OAI.NumberTheory.Langlands.BlochKato.ReplicationClosure
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.PlaceTowerComp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSunClosure
import OAI.NumberTheory.Langlands.MarkerProof
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.Closure
import OAI.NumberTheory.Langlands.Port.PortObserveClosure

/-! Common theater engine. -/

namespace OAI.NumberTheory.Langlands.BlochKato.Theater

open GaloisReciprocity

open ArithmeticIntersections Arith Packet FundamentalCurve Section World

public theorem withProject {p : Prop}
    (k : ∀ [HaveSun] [HaveMarker] [Fam.BasicAPI], Project → p) : p := by
  have := Arith.haveSun
  have := Port.observe
  have := haveMarker
  have := Section.Closed.basic
  apply k
  have := Base.haveDual
  have := Winding.SpindleWireAPI.proved
  have := haveWorld
  have := boothTheory
  have := Booth.lampsAPI
  have := stabilizeAPI
  have := capacityAPI
  have := HaveTiltTrick.proved
  obtain ⟨V⟩ := (inferInstance : Nonempty PlaceTower)
  intro _ _ _ _ _ _ _ _ _ _ real
  exact project_of (fun E _ => inferInstance) V (fun E _ => Mixed.light E V) real

end OAI.NumberTheory.Langlands.BlochKato.Theater
