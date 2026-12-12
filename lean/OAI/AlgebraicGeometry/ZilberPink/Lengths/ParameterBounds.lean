module

public import OAI.AlgebraicGeometry.ZilberPink.Lengths.CompilationBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.LiftConstruction
import all OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Continuity
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.PacketBounds

/-!
# Capsule budget

Adapted from VolumeComparison.Skip.Wrap (`pairApproximation`) and Shipping
(`LiftConstruction.of_prerequisites`).

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel Presentation PeriodBounds HodgeBounds FourierGates VolumeComparison

namespace Screen

private theorem pairApproximator [OperatorBounds] (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ c : PairApproximator n ε, c.M = bound n ε := by
  obtain ⟨m,hm⟩ := compiled n he
  refine ⟨⟨m.M, m.w, EvaluationScale.stamp n m.M, m.w_pos, m.w_le, ?_⟩, hm⟩
  intro ι J K _ _ X d x hx
  obtain ⟨Z,b,h⟩ := m.make d x hx
  refine ⟨Z,b,fun u => ?_⟩
  obtain ⟨q,hq⟩ := h u
  exact ⟨q.outfit, hq.parcel EvaluationScale.Paid.of_prerequisites⟩

theorem liftWitness [OperatorBounds] (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ w D, UniformLiftBound N ε (bound N ε) w D := by
  obtain ⟨c,hc⟩ := pairApproximator N he
  rw [← hc]
  refine ⟨c.w, c.D, c.w_pos, c.w_le, ?_⟩
  intro K _ j k hk n h
  obtain ⟨L, l, ta, td⟩ := h.tepid
  let pair := fun t => cond t j.A j.D
  have offers : ∀ t, (stage hk n L).InputBounds N (pair t)
    | false => ⟨h.crew, td, h.depthD⟩
    | true => ⟨h.crew, ta, h.depthA⟩
  obtain ⟨Z, b, p⟩ := c.send (stage hk n L) pair offers
  obtain ⟨A, a⟩ := p true
  obtain ⟨D, d⟩ := p false
  exact ⟨L, Z, ⟨A, D, b, _⟩, lift_from_witnesses a d l c.w_le rfl⟩

end Screen
end OAI.AlgebraicGeometry.ZilberPink.Lengths
