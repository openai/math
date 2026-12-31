module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalResult
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SingularEmitters

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Results

/-- Every event can signal future null infinity. Light from the singular
emitters reaches each generator and arrives arbitrarily close to the last cut.
An open set of observers of full measure receives the late signals and can
distinguish a common continuum of vacuum extensions by any sufficiently early
tidal reading in a frame transported from launch, or by 44 samples in
independently chosen frames at the crossing. -/
def NakedSingularity (J : ℕ) (profile : Record) (S : ST) (base : Set S) : Prop :=
  (∀ p ∈ S.pts, ∀ v, S.Timelike p v → BddAbove (S.times p v)) ∧
  ∃ (es : Emitters S) (I : Scri S),
    SingularEmitter base es.ray 0 ∧
    (∀ s ∈ Icc (0 : ℝ) 1, SingularEmitter base (es.arc s) 1) ∧
    ContinuousOn es.initial (Icc 0 1) ∧ InjOn es.initial (Icc 0 1) ∧
    profile.Fits es ∧ I.Visible es.Event ∧
    ∃ U, RelOpen (S.launch base) U ∧ U.Nonempty ∧
      S.tan.Null 6 (S.launch base \ U) ∧
      (∀ u ∈ U, S.Receives S.pts es.Event u) ∧
      S.DifferentFutures base 0 J U

/-- At every sufficiently high Sobolev order there are open sets of
asymptotically flat vacuum data on ℝ³ exhibiting visible singularities.
Each set contains smooth data at every positive ADM mass. The common
curvature exponent can be chosen in any open part of an interval above two. -/
theorem stableNakedSingularities :
    ∀ᶠ J : ℕ in atTop, ∃ x y : ℝ, 2 < x ∧ x < y ∧ y ≤ 2 + 4 / J ∧
      ∀ O ⊆ Ioo x y, IsOpen O → O.Nonempty →
        ∃ (profile : Record) (basin : Set AFData),
          profile.Good ∧ profile.ν ∈ O ∧ AFData.Basin J basin ∧
          ∀ d ∈ basin, InMG J space 0 d.data d.Smooth (NakedSingularity J profile) := by
  have abc := theorems_A_B_C
  unfold ABC at abc
  obtain ⟨M, hM⟩ := abc.exists
  filter_upwards [hM] with J hJ
  obtain ⟨_, x, y, hx, hxy, hy, hB, _⟩ := hJ
  refine ⟨x, y, hx, hxy, hy, ?_⟩
  intro O sub ho ne
  obtain ⟨σ, basin, a, hν, _⟩ := hB.basins O sub ho ne
  refine ⟨σ.record, basin, a.pattern.profile, hν, a.data, ?_⟩
  intro d hd
  have h := a.spacetimes d hd
  refine ⟨h.exists_mg, ?_⟩
  intro D hD
  obtain ⟨level, smooth, finite, _, es, I, c, _, vis, observers, _⟩ := h.conclusion D hD
  obtain ⟨U, op, ne, full, receives, e, futures, _⟩ := observers
  refine ⟨level, smooth, finite, es, I, c.emitters.ray.singular,
    fun s hs => (c.emitters.arc s hs).singular, c.emitters.smooth.cont, c.emitters.inj,
    c.profile, vis, U, op, ne, full, receives, futures.launch, e, futures.good,
    futures.excludes, ?_⟩
  intro u hu
  obtain ⟨b, halt, crosses, ⟨_, early⟩, samples⟩ := futures.measurements u hu
  exact ⟨b, halt, crosses, early, samples⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Results
