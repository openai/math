module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.API
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Nest
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Flowing
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Upland
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Primed.Brewery
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat.Deckhouse
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Etch

/-!
# Wald closure
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald


open Studio

public theorem api [Fabric.ForestTheorem] : API := by
  intro K _ _ _ _ _ S p _ g D B A primed chord strong sf vic ill ops
    I _ _ k W ρ T O w s res action ink seated warren
  have c := seated.toCrew
  have deck := c.house (primed.house p chord)
  have etch : Etch O ρ D := by
    intro _ _ _ _ _ _ _ _ _ _ _ price _ nn le _ _ h
    exact c.etch (primed.orchestra strong sf s) price nn le h
  obtain ⟨ws⟩ := has_wells (P := S.P) (fun i => (primed.pos i).le)
    (fun x a b m => ⟨_,(deck x a b).loom m, (deck x a b).chord m⟩) c ill.toBilled
  have nest : Nest g O ρ D W A :=
    ⟨seated, warren, w, res, vic, ill, ops, fun m => ⟨action m,ink m⟩⟩
  exact ⟨ws.river,nest.loft,ws.flows c ill.cut etch s.cont action,nest.wingFin ws⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald
