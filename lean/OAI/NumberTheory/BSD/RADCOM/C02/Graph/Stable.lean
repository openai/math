module
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Service
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Ultra
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Dup
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Pin
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Scale

/-!
# Graph stability provider
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Graph

open OAI.NumberTheory.HeckeWeil AR G Filter

theorem service_proof : Service where
  stable _ _ _ _ := {
    trim := Has.trim
    reset := Has.reset
    dup := fun h _ => h.dup
    focus := Has.focus
    scaled := fun h c _ => h.scaled c
    ultra := fun u _ _ h => has_ultra u h (fun _ hp => .of_forall fun _ => hp)
  }
  ultra u _ _ _ h _ hf := has_ultra u h hf

end OAI.NumberTheory.BSD.RADCOM.Graph
