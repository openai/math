module

public import OAI.NumberTheory.Langlands.EN.Em.Lattice
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Interval completeness

As in `Wflag:thm:EN2-lattice` in P7 wave-entropy: a closed interval is
complete in the state metric; to handle the rank metric apply this fact
together with the ordered estimate and continuity of sorting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN.Em

open Langlands

open Set _root_.Filter
open scoped Topology

variable {K : LabelKit} {G : Geo K} {A : ALab K}

private theorem closed_emits {X : Type} [TopologicalSpace X] {f g : X → State G A.lab}
    (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | Emits A (f x) (g x)} :=
  isClosed_eq ((hf.tens hg).pushState _) (hf.tens hg)

/-- A closed interval is closed in the ambient state space. -/
theorem isClosed_state_Icc (a b : Em G A) : IsClosed (state '' Icc a b) := by
  have eq : state '' Icc a b = {z | Emits A z z} ∩
      ({z | Emits A z a.state} ∩ {z | Emits A b.state z}) := by
    ext z
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.emits, hz⟩
    · rintro ⟨e, lo, hi⟩
      have c : Capped A z := by
        obtain ⟨s, _, ha⟩ := a.capped
        obtain ⟨_, t, hb⟩ := b.capped
        have h : Emits A z (anchor G A.lab (min s t)) :=
          Emits.trans lo (ha.low.mono (min_le_left s t)).emit
        exact ⟨_, _, min_le_right s t, h, Emits.trans hb.high.emit hi⟩
      exact ⟨⟨z, c, e⟩, ⟨lo, hi⟩, rfl⟩
  rw [eq]
  exact (closed_emits continuous_id continuous_id).inter
    ((closed_emits continuous_id continuous_const).inter (closed_emits continuous_const continuous_id))

instance : OrderClosedTopology (Em G A) where
  isClosed_le' := closed_emits (isometry_state.continuous.comp continuous_snd)
    (isometry_state.continuous.comp continuous_fst)

theorem isComplete_Icc (a b : Em G A) : IsComplete (Icc a b) :=
  (isComplete_image_iff isometry_state.isUniformInducing).mp
    (isClosed_state_Icc a b).isComplete

variable [EmCore G]

theorem continuous_rk : Continuous (rk (α := Em G A)) :=
  isometry_state.continuous.lon

theorem continuous_rdist (y : Em G A) : Continuous (rdist · y) := by
  have h (x u : Em G A) : dist (x ⊓ y) (u ⊓ y) ≤ dist x u := by
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    apply le_trans (le_add_of_nonneg_right (sq_nonneg _))
    simpa using sort_dist x y u y
  have hc : Continuous (· ⊓ y) := (LipschitzWith.of_dist_le_mul (K := 1)
    (fun x u => by simpa using h x u)).continuous
  simp only [rdist, gap, inf_comm y]
  exact (continuous_rk.sub (continuous_rk.comp hc)).add (continuous_const.sub
    (continuous_rk.comp hc))

/-- On an interval of width at most `s`. -/
theorem dist_sq_le_rdist {a b : Em G A} {s : ℝ} (hs : 0 ≤ s) (hab : b ≤ shift a s)
    {x y : Em G A} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    dist x y ^ 2 ≤ 2 * s * rdist x y := by
  let z := x ⊓ y
  have h : b ≤ shift z s :=
    hab.trans (shift_mono (le_inf hx.1 hy.1) le_rfl)
  have hx' := ordered_sq (x := z) hs inf_le_left (hx.2.trans h)
  have hy' := ordered_sq (x := z) hs inf_le_right (hy.2.trans h)
  calc
    _ ≤ (dist z x + dist z y)^2 :=
      (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).mpr
        (by rw [dist_comm z x]; exact dist_triangle ..)
    _ ≤ 2 * (dist z x ^ 2 + dist z y ^ 2) := by linarith [sq_nonneg (dist z x - dist z y)]
    _ ≤ 2 * (s * (rk x - rk z) + s * (rk y - rk z)) :=
      mul_le_mul_of_nonneg_left (add_le_add hx' hy') (by norm_num)
    _ = _ := by rw [← mul_add, ← mul_assoc, rdist, gap, gap, inf_comm y]

theorem cauchy_of_rdist (a b : Em G A) (f : Filter (Em G A)) (hne : f.NeBot)
    (hc : Tendsto (fun p => rdist p.1 p.2) (f ×ˢ f) (𝓝 0))
    (hi : f ≤ 𝓟 (Icc a b)) : Cauchy f := by
  obtain ⟨s, hs, hab⟩ := exists_le_translate a b
  have hh : Icc a b ×ˢ Icc a b ∈ f ×ˢ f :=
    prod_mem_prod (le_principal_iff.mp hi) (le_principal_iff.mp hi)
  have sq : Tendsto (fun p => dist p.1 p.2 ^ 2) (f ×ˢ f) (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => sq_nonneg _) ?_
      (show Tendsto (fun p => 2*s*rdist p.1 p.2) (f ×ˢ f) (𝓝 0) by
        simpa using hc.const_mul (2*s))
    filter_upwards [hh] with p hp
    exact dist_sq_le_rdist hs hab hp.1 hp.2
  refine ⟨hne, ?_⟩
  rw [Metric.uniformity_eq_comap_nhds_zero, ← tendsto_iff_comap]
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using sq.sqrt

instance : RankCC (Em G A) where
  complete a b := by
    intro f hc hi
    have hcr : Tendsto (fun p => rdist p.1 p.2) (f ×ˢ f) (𝓝 0) := by
      let := Ranked.metricSpace (Em G A)
      rw [Cauchy, Metric.uniformity_eq_comap_nhds_zero, ← tendsto_iff_comap] at hc
      exact hc.2
    have hne : f.NeBot := by
      let := Ranked.metricSpace (Em G A)
      exact hc.1
    obtain ⟨x, hx, hlim⟩ := isComplete_Icc a b f (cauchy_of_rdist a b f hne hcr hi) hi
    have lim := ((continuous_rdist x).tendsto x).mono_left hlim
    rw [rdist_self] at lim
    let := Ranked.metricSpace (Em G A)
    exact ⟨x, hx, tendsto_id'.mp (tendsto_iff_dist_tendsto_zero.mpr lim)⟩

end OAI.NumberTheory.Langlands.EN.Em
