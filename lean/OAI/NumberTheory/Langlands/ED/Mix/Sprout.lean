module

public import OAI.NumberTheory.Langlands.ED.Mix.SeedExposure
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.API
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.Seed

public section
namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections FundamentalCurve Arith Filter
open Jet.Low

lemma sprout [Jet.GenericAPI] [SlotJetAPI] : SeedExposure where
  close h _ _ ok _ b _ _ hx z _ he := by
    have d := Desk.mk h.tape h.label h.separation h.slots.ambient ok b
    exact (Profile.edge_valid _ _).mp
      ((seed_edge d h.toSetup.genericLaws h.slotJets.port hx z he).mono
        (fun _ u v => ⟨d.anti v.2.2,u⟩))

end OAI.NumberTheory.Langlands.ED.Mix
