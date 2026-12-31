module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Results.ScopeTheorem
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Abode
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.W.WClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.AlgebraClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stitch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.EngineClosure

/-!
# Closure: Copying and prices
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open Vertical

theorem results [Engine] [VerticalSystem] [VerticalSystem.Law]
    [ResidentAPI] [VenueAPI] : Results := by
  have := W.save
  have := digitLaws
  exact
    { law := inferInstance
      venue := inferInstance
      upgrades := inferInstance
      digits := inferInstance
      tests := W.tests
      copying := W.copying
      synchronization _ _ _ hx a _ hr _ hq := sync hx a hr hq
      stack c a t B o h :=
        have g := B.onCut o h
        ⟨B.price a t c o g,fun _ hi => B.bill_fin o g hi c a,
          fun h => B.request_managed a t o g h.ne⟩
      prices := W.pricing.2.2
      packets c P a A o := Show.packets c P a A o
      leaf _ a _ h _ g := ⟨g.run .., (g.fair a h.valid).managed⟩
      manages _ h := h.managed
      meaning _ h :=
        ⟨fun c => Request.resident c h, fun w _ _ => Request.free_iff w h⟩ }

theorem complete : ∃ e : Engine, ∃ s : VerticalSystem, @Results e s := by
  let := engine
  obtain ⟨s, law, _, res, ven⟩ := build_script
  exact ⟨_, s.system, @results _ s.system law res ven⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
