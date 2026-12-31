module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Energy
public import OAI.NumberTheory.Langlands.Profile.Weight
public import Mathlib.Topology.Semicontinuity.Basic

/-! Some consequences and profile formulations of the energy laws. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Function Set Filter _root_.MeasureTheory TimeGroup
open scoped ENNReal NNReal Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {E : (TimeGroup G → ℝ) → ℝ≥0∞}

theorem energyHeight_ne_top_iff (w : ℝ) (f : Profile G) :
    energyHeight E w f ≠ ∞ ↔ E f.signal ≠ ∞ := by
  simp [energyHeight]

theorem HasAffineHeight.ne_top_iff {h : ℝ → Profile G → ℝ≥0∞}
    (hh : HasAffineHeight h E) {w : ℝ} {f : Profile G} (hf : f.mass < w) :
    h w f ≠ ∞ ↔ E f.signal ≠ ∞ := by
  rw [hh f w hf, energyHeight_ne_top_iff]

namespace Semienergy
variable (h : Semienergy E)
include h

theorem lattice_signal_ne_top {f g : Profile G} (hf : E f.signal ≠ ∞)
    (hg : E g.signal ≠ ∞) :
    E (f ⊔ g).signal ≠ ∞ ∧ E (f ⊓ g).signal ≠ ∞ := by
  obtain ⟨w, hw⟩ := exists_gt (f ⊔ g).mass
  rw [← energyHeight_ne_top_iff w] at hf hg
  rw [← energyHeight_ne_top_iff w, ← energyHeight_ne_top_iff w]
  exact ENNReal.add_ne_top.mp (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf,hg⟩)
    (h.submodular _ _ _ hw))

theorem lattice_ne_top {f g : Profile G} (hf : E f ≠ ∞) (hg : E g ≠ ∞) :
    E (f ⊔ g : Profile G) ≠ ∞ ∧ E (f ⊓ g : Profile G) ≠ ∞ := by
  simpa only [Profile.signal_sup, Profile.signal_inf, Profile.signal_profile] using
    h.lattice_signal_ne_top (f := f.profile) (g := g.profile) (by simpa) (by simpa)

theorem profile_smul (f : Profile G) (c : ℝ≥0) :
    E (c • f : Profile G) = (c : ℝ≥0∞)^2 * E f :=
  h.smul f.isSignal f.nonneg c

theorem profile_left (f : Profile G) (z : TimeGroup G) :
    E (f.left z) = E f :=
  h.mul_left f.isSignal f.nonneg z⁻¹

theorem profile_right (f : Profile G) (z : TimeGroup G) :
    E (f.right z) = E f :=
  h.mul_right f.isSignal f.nonneg z⁻¹

theorem profile_check (f : Profile G) : E f.check = E f :=
  h.inv f.isSignal f.nonneg

theorem profile_lsc {K : Set (TimeGroup G)} (hK : IsCompact K) :
    LowerSemicontinuousOn (fun f : Profile G ↦ E f) {f | support f ⊆ K} := by
  rw [lowerSemicontinuousOn_iff]
  intro f hf c hc
  by_contra hn
  obtain ⟨u, hu, hw⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp hn).and_eventually eventually_mem_nhdsWithin)
  have hd := tendsto_iff_dist_tendsto_zero.mp (hu.mono_right nhdsWithin_le_nhds)
  simp only [Profile.dist_eq] at hd
  have hl := h.lsc hK (fun n ↦ (u n).toFun) f f.isSignal f.nonneg hf
    (fun n ↦ ⟨(u n).isSignal, (u n).nonneg, (hw n).2⟩) hd
  exact hc.not_ge (hl.trans <| liminf_le_of_frequently_le
    (Eventually.frequently (.of_forall fun n ↦ not_lt.mp (hw n).1)))

theorem signal_lsc {K : Set (TimeGroup G)} (hK : IsCompact K) :
    LowerSemicontinuousOn (fun f : Profile G ↦ E f.signal) {f | support f ⊆ K} :=
  (h.profile_lsc hK).comp (Profile.continuousOn_signal hK)
    fun f hf ↦ by simpa using hf

end Semienergy

end OAI.NumberTheory.Langlands.ArithmeticIntersections
