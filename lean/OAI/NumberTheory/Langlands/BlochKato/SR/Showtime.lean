module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Orchestra
public import OAI.NumberTheory.Langlands.BlochKato.Engine.PrefixAPI
import OAI.NumberTheory.Langlands.BlochKato.SR.Venue.Booked.RootExists
import OAI.NumberTheory.Langlands.BlochKato.SR.Root.MoundExists
import OAI.NumberTheory.Langlands.BlochKato.SR.Arena.Loop.OnAir
import OAI.NumberTheory.Langlands.BlochKato.SR.Arena.Mound.Shelter
import OAI.NumberTheory.Langlands.BlochKato.SR.Arena.Mound.CellarStock

/-!
# Pressure and arena recovery
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

theorem showtime [Engine.PrefixAPI] : Orchestra := by
  intro K _ _ _ n m B S T
  refine ⟨T.allowance, fun V h => ?_⟩
  obtain ⟨r⟩ := h.root
  obtain ⟨A,e,_,a⟩ := r.mound
  have b := a.toLoop.onAir h.leased
  exact ⟨A,e,a.stable,b.capital,b.listens,b.prices,b.broadcast,_,a.stock⟩

end OAI.NumberTheory.Langlands.BlochKato.SR
