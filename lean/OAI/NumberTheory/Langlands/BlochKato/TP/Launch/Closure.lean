module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.LaunchAPI.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.API
public import OAI.NumberTheory.Langlands.ED.Code.Unary
public import OAI.NumberTheory.Langlands.ED.Code.Infinite
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RectClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Proof
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.CompletionClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.ActorResult
import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.GeometryDone
import OAI.NumberTheory.Langlands.BlochKato.TP.RadAPI.RadClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.SeamAPI.SeamClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.SlotAPI.SlotClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.HeroClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.AssemblyClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JetClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FixturesProof

/-!
# Closure of launch, modulo ED inputs
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Launch

open ED ED.Torsion ED.Code

public theorem launchAPI [Division] [TorsionData] [Phases]
    [Division.Laws] [TorsionLaws] [PhaseLaws] [UnaryLaws] [InfiniteLaws]
    [Edges.IntegralAPI] : LaunchAPI := by
  obtain ⟨_, _, ⟨_⟩⟩ := Cap.exists_package
  have := Cap.actorLaws
  have := edgeGeometryDone
  have := RadAPI.proved
  have := SeamAPI.proved
  have := SlotAPI.proved
  have := Local.jetAPI
  have := Studio.haveRect
  have := Studio.haveFixtures
  constructor
  intro K d _ _ _ _ _ _ _ _ _ _ _ _ _ R _ χ
  apply launchVia Point.completion R χ
  intro w W ready
  obtain ⟨sparks, hero⟩ := Y.heroAPI R χ w W (Pixel.kit R).mark ready
  have assembled := Y.assemblyAPI R χ w W ready sparks
  exact ⟨assembled.ok, hero assembled, assembled.face⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Launch
