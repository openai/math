module

public import OAI.NumberTheory.Langlands.BZ.GridTheory
import OAI.NumberTheory.Langlands.BZ.Geo.GeoLayer
import OAI.NumberTheory.Langlands.BZ.PairTheoryClosure

/-!
# Closure for GridTheory
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

theorem gridTheory : AllGridTheory := by
  have := pairTheory
  exact fun _ _ => ⟨fun h _ _ hp ht hc hd ↦
    Geo.pairs_sum h hp ht hc hd (fun g ↦ Geo.layer g h _ _)⟩

end OAI.NumberTheory.Langlands.BZ
