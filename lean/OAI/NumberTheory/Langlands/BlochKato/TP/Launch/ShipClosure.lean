module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Cargo
public import OAI.NumberTheory.Langlands.ArtinContact
public import OAI.NumberTheory.Langlands.ContactMarginal
public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.MotionProjection
public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.API
public import OAI.NumberTheory.Langlands.ED.Code.Unary
public import OAI.NumberTheory.Langlands.ED.Code.Infinite
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RectClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.ShipProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.IbexClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Timber.ConcertClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.RefineAPI.RefineClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.SculptClosure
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
# Shipping closure, modulo ED inputs
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Launch

open ED ED.Torsion ED.Code

set_option autoImplicit false

variable [Division] [TorsionData] [Phases]
  [Division.Laws] [TorsionLaws] [PhaseLaws] [UnaryLaws] [InfiniteLaws]
  [Edges.IntegralAPI]
  {K d : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [GalCompact K] [Stabilizers K] [HasContact K]
  [StabProjection K] [ArtinContact K] [ContactMarginal K] [PrimeDistribution K]
  [Fintype d]

-- Keep fixed ambient API (also accepting StabProjection and ArtinContact).
set_option linter.unusedSectionVars false in
public theorem ship (R : Rates K) [R.Valid] (χ : Chime K d) {X : Extra K}
    (h : Cargo R χ X) : Payload R χ X := by
  obtain ⟨_, _, ⟨_⟩⟩ := Cap.exists_package
  have := Cap.actorLaws
  have := edgeGeometryDone
  have := RadAPI.proved
  have := SeamAPI.proved
  have := SlotAPI.proved
  have := RefineAPI.proved
  have := Local.jetAPI
  have := Studio.haveRect
  have := Studio.haveFixtures
  let := Epoch.standard
  have kit := Pixel.kit R
  refine ship_via R χ kit.mark kit.ghost ?_
    (fun _ W _ => finiteIbex W) (fun _ _ timber => timber.concert) h
  intro w W ready panels
  obtain ⟨sparks, -⟩ := Y.heroAPI R χ w W kit.mark ready
  exact ⟨Y.assemblyAPI R χ w W ready sparks,
    RefineAPI.refines ready panels, Y.sculptAPI R χ w W ready⟩

public theorem payload (R : Rates K) [R.Valid] (χ : Chime K d) :
    Payload R χ (fun _ _ _ => True) := by
  apply ship
  intro _ _ _ _ _ _ _
  trivial

end OAI.NumberTheory.Langlands.BlochKato.TP.Launch
