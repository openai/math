module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.MorphP
import OAI.NumberTheory.Langlands.Profile.StepApprox
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Completing profiles
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Finite G] [DiscreteTopology G]
variable {L : Type*} [CompleteLattice L] [Ranked L] [RankCC L]

/-- Extend the step-profile morphism to all profiles. -/
theorem MorphP.close {P : Profile G → L} {w : ℝ} (h : MorphP P w) :
    ∃ Q : Profile G → L, (∀ f, f.Step → Q f = P f) ∧
      (∀ f g, Q (f ⊔ g) = Q f ⊔ Q g) ∧
      (∀ f, rk (Q f) = min w f.mass * rk (⊤ : L) / w) := by
  let := Ranked.metricSpace L
  have := RankMetric.completeSpace L
  have := RankMetric.topologicalLattice L
  let s := {f : Profile G | f.Step}
  have hs : Dense s := Profile.dense_step
  let p := s.domRestrict P
  let c : NNReal := ⟨rk (⊤ : L) / w, div_nonneg h.rk_pos.le h.w_pos.le⟩
  have hp : LipschitzWith c p := by
    refine LipschitzWith.of_dist_le_mul fun f g => (h.rdist_le f.2 g.2).trans ?_
    rw [mul_div_assoc, mul_comm (dist _ _)]
    exact le_rfl
  let Q := hs.extend p
  have hc : Continuous Q := (hs.uniformContinuous_extend hp.uniformContinuous).continuous
  have he (f) (hf : f ∈ s) : Q f = P f :=
    hs.extend_eq hp.continuous ⟨f, hf⟩
  refine ⟨Q, he, ?_, ?_⟩
  · intro f g
    refine (hs.prod hs).induction
      (P := fun x => Q (x.1 ⊔ x.2) = Q x.1 ⊔ Q x.2) ?_ ?_ (f, g)
    · intro x hx
      rw [he _ (Profile.Step.sup hx.1 hx.2), he _ hx.1, he _ hx.2, h.sup hx.1 hx.2]
    · exact isClosed_eq (hc.comp (continuous_fst.sup continuous_snd))
        ((hc.comp continuous_fst).sup (hc.comp continuous_snd))
  · refine hs.induction (fun f hf => by rw [he f hf, h.rank hf]) ?_
    exact isClosed_eq (continuous_rk.comp hc)
      (((continuous_const.min Profile.continuous_mass).mul continuous_const).div_const _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
