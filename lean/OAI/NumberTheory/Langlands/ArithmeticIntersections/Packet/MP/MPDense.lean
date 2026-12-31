module

public import OAI.NumberTheory.Langlands.MPMore
import OAI.NumberTheory.Langlands.Profile.ConvDense

/-! Smoothing sequence for multi-profiles. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

namespace MP

open Langlands

open Langlands.TimeGroup

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
  {ι : Type*}
  [SecondCountableTopology G]

variable (G) in
/-- A single positive additive approximation scheme; in particular preserves inequalities. -/
theorem exists_smoothing (ι : Type*) :
    ∃ s : ℕ → (MP G ι →ₗ[ℝ≥0] MP G ι),
      (∀ n f, (s n f).Jordan) ∧
      (∀ n f, (s n f).support ⊆ f.support) ∧
      (∀ n f, (s n f).mass = f.mass) ∧
      (∀ n f, (s n f).moment = f.moment) ∧
      ∀ f, Tendsto (fun n ↦ s n f) atTop (𝓝 f) := by
  obtain ⟨e, hm, ht, _, _, hc, _⟩ := Profile.exists_approx_identity (G := G)
  let s : ℕ → (MP G ι →ₗ[ℝ≥0] MP G ι) := fun n ↦ {
    toFun f := f.mapRange (e n).convolve (Profile.convolve_zero _)
    map_add' f g := Finsupp.ext fun i ↦ Profile.convolve_add _ (f i) (g i)
    map_smul' c f := Finsupp.ext fun i ↦ Profile.convolve_smul _ (f i) c
  }
  have hs (n f) : (s n f).support ⊆ f.support :=
    Finsupp.support_mapRange (hf := Profile.convolve_zero (e n))
  have ha (n f i) : s n f i = (e n).convolve (f i) := rfl
  refine ⟨s, fun n f i ↦ (ha n f i).symm ▸ Profile.jordan_convolve .., hs, ?_, ?_, ?_⟩
  · intro n f
    rw [mass_eq_sum (hs n f), mass_eq_sum (f := f) (by rfl)]
    simp [ha, hm]
  · intro n f
    rw [moment_eq_sum (hs n f), moment_eq_sum (f := f) (by rfl)]
    simp [ha, ht]
  · intro f
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hd (n) : dist (s n f) f = ∑ i ∈ f.support, dist ((e n).convolve (f i)) (f i) :=
      dist_eq_sum (hs n f) (by rfl)
    simp_rw [hd]
    simpa using tendsto_finsetSum f.support
      (fun i _ ↦ tendsto_iff_dist_tendsto_zero.mp (hc (f i)))

theorem exists_jordan_approx (f : MP G ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : MP G ι, g.Jordan ∧ g.support ⊆ f.support ∧
      g.mass = f.mass ∧ g.moment = f.moment ∧ dist g f < ε := by
  obtain ⟨s, hj, hs, hm, ht, hc⟩ := exists_smoothing G ι
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp (hc f) ε hε).exists
  exact ⟨_, hj n f, hs n f, hm n f, ht n f, hn⟩

theorem dense_jordan : Dense {f : MP G ι | f.Jordan} := by
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨g, hg, _, _, _, h⟩ := exists_jordan_approx f hε
  exact ⟨_, hg, by rwa [dist_comm]⟩

end MP

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
