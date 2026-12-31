module

public import OAI.NumberTheory.Langlands.AG.Reliquary.PortTransport
import OAI.NumberTheory.Langlands.AG.Reliquary.PortGeometry

/-! Assembly for comparison to ordinary branch model. -/

namespace OAI.NumberTheory.Langlands.AG.Reliquary

open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
variable [ChowCharge k] [Orientation k]

private lemma complete {X : Space k} (A : Port X)
    (h : Function.Bijective (charge A.i A.support)) : A.Complete := by
  intro α
  obtain ⟨H, hH⟩ := h.surjective (α.pick A.classified.w)
  exact ⟨H, hH, fun _ z => h.injective (z.trans hH.symm)⟩

variable [ChargeAPI k] [CarrierAPI k] [BranchExcisionAPI k] [GComparison k]
variable [FlatBasic k] [ChowModelAPI k] [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
variable {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]

public lemma capsule (g : Branch.Grounded p k)
    (ordinary : ∀ (X : Space k) [QP X] (d : ℕ), Smooth (toPt X) → PureDim X d →
      ∀ A : Port X, QP A.Z → Function.Bijective (charge A.i A.support))
    (perfected : ∀ (X : Space k) [PerfectLocal p X] (d : ℕ), SmoothModel p X d →
      ∀ A : Port X, Function.Bijective (charge A.i A.support)) :
    Capsule k p := by
  intro X X₀ _ _ d hs hd h hh A
  obtain ⟨B, C, qp, red, ⟨L⟩, ⟨R⟩⟩ := geometry g hh A
  have m₀ := hs.smoothModel p hd
  have m := hh.smoothModel_iff.mp m₀.perfection
  have := m.good
  have := m₀.good
  have := m₀.perfection.good
  refine ⟨sound A, fun px => complete A (perfected _ _ m A),
    B, C, ?_, sound C, complete C (perfected _ _ m₀.perfection C),
    ⟨L, transport L⟩, ⟨R, transport R⟩⟩
  refine ⟨sound B, qp, red, complete B (ordinary _ _ hs hd B qp), fun α => ?_⟩
  obtain ⟨ξ, hξ⟩ := (G.rr_bijective B.Z).surjective (α.eval (rrClass X₀))
  exact ⟨ξ, hξ.symm, fun _ hz => (G.rr_bijective B.Z).injective (hz.symm.trans hξ.symm)⟩

end OAI.NumberTheory.Langlands.AG.Reliquary
