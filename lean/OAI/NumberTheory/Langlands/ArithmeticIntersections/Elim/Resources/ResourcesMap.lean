module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Seeds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor

/-!
# Transfer of elimination resources
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open Arith

theorem Resources.map {O R : Arith} (r : Resources O) {m : Map O R} (hm : m.Strong) :
    Resources R where
  places := by
    obtain ⟨v, h⟩ := r.places
    exact ⟨fun i => m.place (v i), fun _ _ ne => (m.coprime_iff rfl rfl).mpr (h ne)⟩
  ranks c pos := by
    obtain ⟨A, hn, hc⟩ := r.ranks c pos
    exact ⟨m.bundle A, (hm.neutral_bundle_iff A).mpr hn, (m.rank_eq _).trans hc⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
