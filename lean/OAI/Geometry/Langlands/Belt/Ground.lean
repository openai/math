module

public import OAI.NumberTheory.Langlands.Velocity
public import OAI.NumberTheory.Langlands.LocalRealization
public import OAI.NumberTheory.Langlands.Serre.AbelDefs
public import OAI.NumberTheory.Langlands.LocalLaw
import OAI.NumberTheory.Langlands.VelocityClosure
import OAI.NumberTheory.Langlands.GenericClosure
import OAI.NumberTheory.Langlands.LocalRealizationClosure
import OAI.NumberTheory.Langlands.LawProof
import OAI.NumberTheory.Langlands.Serre.AbelClosure

/-!
# Availability ledger
-/

namespace OAI.Geometry.Langlands.Belt

open NumberTheory.Langlands

universe u

public theorem availability :
    VelocityKit.{u} ∧
    Serre.Available.{u} ∧
    LocalLimitsKit.{0,u} ∧
    ∃ _ : GenericKit.{u}, Nonempty RealizationKit.{u} :=
  letI : GenericKit.{u} := GenericKit.proved
  ⟨velocityKit, Serre.available, localLimitsKit,
   GenericKit.proved, ⟨RealizationKit.proved⟩⟩

end OAI.Geometry.Langlands.Belt
