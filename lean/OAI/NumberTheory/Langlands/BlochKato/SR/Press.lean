module

public import OAI.NumberTheory.Langlands.BlochKato.Order
public import OAI.NumberTheory.Langlands.BlochKato.Producers
public import OAI.NumberTheory.Langlands.BlochKato.SR.Writer

/-!
# Final pressure comparison
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [PeriodRings] [LocalWDData]

theorem press [AnalyticOrders]
    (nav : Navigation) (closing : Closing) (writer : Writer)
    (sr : SRProducer K) (O : Origins K) {S : Roll K} (recS : S.Records)
    (rent : ∀ {n m} {B : Movie K n m}, Cast B → B.Produced O → Supply B S) :
    UpperRat := by
  intro p hprime V ι geom simple weight m c ext lin
  rcases m.eq_zero_or_pos with hz|hm
  · rw [hz, Int.ofNat_zero]
    exact (geom.normalization ι).central_nonneg weight
  obtain ⟨B, hs, produced, -⟩ := sr O recS geom simple weight hm c ext lin
  let s : Cast B := ⟨hs.toSound, hs.weight, hs.mask, hs.pivot⟩
  have : NeZero V.dim := ⟨s.n_pos.ne'⟩
  have bound := closing _ _ _ hs.nonneg (s.atom hs.atom) _ (nav.complete _)
    (writer B S s hs (rent s produced))
  have hp : 0 < (V.dim : ℝ) := Nat.cast_pos.mpr s.n_pos
  replace bound := (div_le_div_iff_of_pos_right hp).mp bound
  exact_mod_cast bound

end OAI.NumberTheory.Langlands.BlochKato.SR
