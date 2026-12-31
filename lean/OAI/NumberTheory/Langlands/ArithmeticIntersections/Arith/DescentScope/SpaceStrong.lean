module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI

/-! Descent scope persists in existentially closed strong extensions. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public lemma DescentScope.strong {R S : Arith} (h : R.DescentScope) (ec : ∃ Λ, S.EC Λ)
    (m : Map R S) (s : m.Strong) : S.DescentScope := by
  obtain ⟨v,k⟩ := h.2.1
  refine ⟨ec, ⟨fun i => m.place (v i), fun i j n => (m.coprime_iff rfl rfl).mpr (k n)⟩, ?_⟩
  intro r hr
  obtain ⟨A,a,b⟩ := h.2.2 r hr
  exact ⟨m.bundle A,(s.neutral_bundle_iff A).mpr a, (m.rank_eq _).trans b⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
