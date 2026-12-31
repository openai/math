module

public import OAI.NumberTheory.Langlands.Mean.Mass
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic.Linarith

/-!
Uniform convergence passes through means. For a tight mean, pointwise
convergence suffices if the family is eventually uniformly bounded and
asymptotically equicontinuous.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Set Filter Topology

variable {α β ι : Type*}

/-- Asymptotic equicontinuity. -/
@[expose] def EquiRes [TopologicalSpace α] {B : ι → Type*} [∀ i, PseudoMetricSpace (B i)]
    (l : Filter ι) (F : ∀ i, α → B i) : Prop :=
  ∀ x, ∀ ε : ℝ, 0 < ε → ∃ s ∈ 𝓝 x, ∀ᶠ i in l, ∀ y ∈ s, dist (F i y) (F i x) ≤ ε

section

variable [TopologicalSpace α] [PseudoMetricSpace β] {F : ι → α → β} {l : Filter ι}
  [l.NeBot] {f : α → β}

lemma EquiRes.continuous (h : EquiRes l F)
    (hf : ∀ x, Tendsto (fun i ↦ F i x) l (𝓝 (f x))) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨s, hs, h'⟩ := h x _ (half_pos he)
  refine mem_of_superset hs fun y hy ↦ lt_of_le_of_lt ?_ (half_lt_self he)
  exact le_of_tendsto ((hf y).dist (hf x)) (h'.mono (fun i hi ↦ hi y hy))

lemma EquiRes.locally (h : EquiRes l F)
    (hf : ∀ x, Tendsto (fun i ↦ F i x) l (𝓝 (f x))) : TendstoLocallyUniformly F f l := by
  refine Metric.tendstoLocallyUniformly_iff.mpr fun ε he x ↦ ?_
  have he3 : 0 < ε / 3 := by positivity
  obtain ⟨s, hs, h'⟩ := h x _ he3
  refine ⟨s, hs, ?_⟩
  filter_upwards [h', Metric.tendsto_nhds.mp (hf x) _ he3] with i hi hix y hy
  have hyx := le_of_tendsto ((hf y).dist (hf x)) (h'.mono (fun i hi ↦ hi y hy))
  refine (dist_triangle4_right _ _ (f x) (F i x)).trans_lt ?_
  rw [dist_comm (f x) _]
  linarith [hi y hy]

end

namespace Mean

variable {F : ι → α → ℝ} {l : Filter ι} {f : α → ℝ}

lemma tendsto_uniform (μ : Mean α) (h : TendstoUniformly F f l) :
    Tendsto (fun i ↦ μ (F i)) l (𝓝 (μ f)) := by
  refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp h _ (half_pos he)] with i hi
  rw [dist_comm]
  exact (μ.dist_le (fun x ↦ (hi x).le)).trans_lt (half_lt_self he)

variable [TopologicalSpace α] {μ : Mean α}

lemma Tight.tendsto_local (h : μ.Tight) (hc : TendstoLocallyUniformly F f l)
    (hb : ∃ C, ∀ᶠ i in l, ∀ x, |F i x| ≤ C) :
    Tendsto (fun i ↦ μ (F i)) l (𝓝 (μ f)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  obtain ⟨C, hb⟩ := hb
  let D := max (C + C) 1
  have hd : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  have huniv := tendstoLocallyUniformlyOn_univ.mpr hc
  have hf (x : α) : |f x| ≤ C :=
    le_of_tendsto (huniv.tendsto_at (mem_univ x)).abs (hb.mono fun i hi ↦ hi x)
  refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
  obtain ⟨K, hK, hk⟩ := h _ (div_pos (half_pos he) hd)
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (huniv.mono (subset_univ K))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ (half_pos he), hb] with i hi hib
  rw [dist_comm, Real.dist_eq, ← μ.sub]
  have hD (x : α) : |f x - F i x| ≤ D :=
    (abs_sub ..).trans ((add_le_add (hf x) (hib x)).trans (le_max_left _ _))
  calc
    _ ≤ μ (fun x ↦ |f x - F i x|) := μ.abs_le_mean_abs (.of_abs_le hD)
    _ ≤ ε / 2 * μ.mass K + D * (1 - μ.mass K) :=
      μ.le_mass (HasBound.of_abs_le hD).abs (fun x hx ↦ (hi x hx).le) (fun x _ ↦ hD x)
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt
      (mul_le_of_le_one_right (half_pos he).le (μ.mass_le_one _))
      (by rw [mul_comm, ← lt_div_iff₀ hd]; exact sub_lt_comm.mp hk)
    _ = ε := add_halves _

lemma Tight.tendsto (h : μ.Tight) (he : EquiRes l F)
    (hb : ∃ C, ∀ᶠ i in l, ∀ x, |F i x| ≤ C)
    (hc : ∀ x, Tendsto (fun i ↦ F i x) l (𝓝 (f x))) :
    Tendsto (fun i ↦ μ (F i)) l (𝓝 (μ f)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  exact h.tendsto_local (he.locally hc) hb

end Mean

end OAI.NumberTheory.Langlands
