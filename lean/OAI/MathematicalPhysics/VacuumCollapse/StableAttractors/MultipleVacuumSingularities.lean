module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalResult
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SingularEmitters

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Results

/-- Each region contains the late events of a null emitter and a family of
timelike emitters whose initial conditions form a continuous injective arc.
Observers in each region receive the late signals, have finite future lifetimes
and distinguish the same continuum of continuations by a single early tidal
reading in a transported launch frame, or by 44 samples in independent frames. -/
def MultipleCollapse {n : ℕ} (J : ℕ) (Λ : ℝ) (profile : Fin n → Record)
    (S : ST) (base : Set S) : Prop :=
  ∃ (region : Fin n → Set S) (es : Fin n → Emitters S) (U : Fin n → Set S.TanPt),
    (∀ i, region i ⊆ S.pts ∧ (region i).Nonempty ∧
      SingularEmitter base (es i).ray 0 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, SingularEmitter base ((es i).arc s) 1) ∧
      ContinuousOn (es i).initial (Icc 0 1) ∧ InjOn (es i).initial (Icc 0 1) ∧
      (profile i).Fits (es i) ∧
      ∃ L, ∀ p τ, L ≤ τ → (es i).Event p τ → p ∈ region i) ∧
    (∀ i j, i ≠ j → ∀ p ∈ region i, ∀ q ∈ region j, ¬ S.Le p q) ∧
    (∀ i, RelOpen (S.launch base) (U i) ∧ (U i).Nonempty ∧
      ∀ u ∈ U i, S.Receives (region i) (es i).Event u ∧
        ∃ t > 0, S.times u.base u.vec ∩ Ici 0 = Ico 0 t) ∧
    S.DifferentFutures base Λ J (⋃ i, U i)

/-- On every closed connected smooth three-manifold, for every cosmological
constant and positive number of regions, there is an open set of vacuum data
with causally unrelated singularities. Each region's curvature exponent can
be selected in an independently specified open subset of a common interval. -/
theorem multipleVacuumSingularities :
    ∀ᶠ J : ℕ in atTop, ∃ x y : ℝ, 2 < x ∧ x < y ∧ y ≤ 2 + 4 / J ∧
      ∀ N : Atlas 3, N.ClosedConn → ∀ (Λ : ℝ) (n : ℕ), 0 < n →
        ∀ O : Fin n → Set ℝ, (∀ i, O i ⊆ Ioo x y ∧ IsOpen (O i) ∧ (O i).Nonempty) →
          ∃ profile : Fin n → Record, (∀ i, (profile i).Good ∧ (profile i).ν ∈ O i) ∧
            ∃ basin, CData.Basin N Λ J basin ∧
              ∀ d ∈ basin, InMG J N Λ d (CData.Valid N Λ ⊤ d) (MultipleCollapse J Λ profile) := by
  have abc := theorems_A_B_C
  unfold ABC at abc
  obtain ⟨M, hM⟩ := abc.exists
  filter_upwards [hM] with J hJ
  obtain ⟨_, x, y, hx, hxy, hy, _, hC⟩ := hJ
  refine ⟨x, y, hx, hxy, hy, ?_⟩
  intro N hN Λ n hn O hO
  obtain ⟨σ, hσ, basin, hb, all⟩ := hC N hN Λ n hn O hO
  refine ⟨fun i => (σ i).record, fun i => ⟨(hσ i).1.profile, (hσ i).2⟩, basin, hb, ?_⟩
  intro d hd
  have h := all d hd
  refine ⟨h.exists_mg, ?_⟩
  intro D hD
  obtain ⟨level, smooth, patch, es, U, collapses, separate, observers, e, futures, _⟩ :=
    h.conclusion D hD
  refine ⟨level, smooth, fun i => (patch i).region, es, U, ?_, separate, ?_, ?_⟩
  · intro i
    have c := collapses i
    obtain ⟨u, hu⟩ := (observers i).2.1
    obtain ⟨recv, t, ht, times, _⟩ := (observers i).2.2 u hu
    refine ⟨?_, ?_, c.emitters.ray.singular,
      fun s hs => (c.emitters.arc s hs).singular, c.emitters.smooth.cont, c.emitters.inj,
      c.profile, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact c.embedded.isoEmb.emb.maps hz
    · exact ⟨_, recv.stays (times.symm ▸ (show (0 : ℝ) ∈ Ico 0 t from ⟨le_rfl, ht⟩))⟩
    · obtain ⟨L, hs⟩ := recv.signal
      refine ⟨L, fun p τ hτ hp => ?_⟩
      obtain ⟨_, _, _, a, _, _, path, start, _⟩ := hs p τ hτ hp
      exact start ▸ (path 0 ⟨le_rfl, zero_le_one⟩).2
  · intro i
    refine ⟨(observers i).1, (observers i).2.1, ?_⟩
    intro u hu
    obtain ⟨recv, t, ht, times, _⟩ := (observers i).2.2 u hu
    exact ⟨recv, t, ht, times⟩
  · -- The family `e` is shared by every region.
    have first := futures ⟨0, hn⟩
    refine ⟨iUnion_subset fun i => (futures i).launch, e, first.good, first.excludes, ?_⟩
    intro u hu
    obtain ⟨i, hi⟩ := mem_iUnion.mp hu
    obtain ⟨b, halt, crosses, ⟨_, early⟩, samples⟩ := (futures i).measurements u hi
    exact ⟨b, halt, crosses, early, samples⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Results
