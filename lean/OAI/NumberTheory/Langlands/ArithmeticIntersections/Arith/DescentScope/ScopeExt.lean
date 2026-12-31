module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor

/-! Descent scope passes to EC extensions. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem DescentScope.extension {R S : Arith} (h : R.DescentScope) (g : Map R S)
    (hg : g.Strong) {Λ} (he : S.EC Λ) :
    S.DescentScope := by
  refine ⟨⟨Λ, he⟩, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := h.2.1
    exact ⟨fun n => g.place (v n), fun _ _ h => (g.coprime_iff rfl rfl).mpr (hv h)⟩
  · intro r hr
    obtain ⟨A, ha, hA⟩ := h.2.2 r hr
    exact ⟨g.bundle A, (hg.neutral_bundle_iff A).mpr ha, (g.rank_eq _).trans hA⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
