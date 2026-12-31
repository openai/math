module

public import OAI.NumberTheory.Langlands.BTEnergy

/-!
# Call integration in limits
-/

@[expose] public section

open Filter Topology MeasureTheory
namespace OAI.NumberTheory.Langlands.BT

variable {ι : Type*} {X : ι → Type*} [∀ i, Lattice (X i)] [∀ i, Ranked (X i)] [∀ i, BT (X i)]
    {l : Filter ι} [l.NeBot] {x y : ∀ i, X i} {f : ℝ → ℝ} {m : ℝ}

variable (hm : Tendsto (fun i => mass (X i)) l (𝓝 m))
    (hf : ∀ t : ℝ, Tendsto (fun i => gap (x i) (shift (y i) t)) l (𝓝 (f t)))

include hm hf in
theorem continuous_of_tendsto_gap : Continuous f := by
  have hm0 : 0 ≤ m := ge_of_tendsto' hm (fun _ => mass_nonneg)
  have hl : LipschitzWith (NNReal.mk m hm0) f := LipschitzWith.of_dist_le_mul fun a b =>
    le_of_tendsto_of_tendsto' ((hf a).dist (hf b)) (hm.mul_const (dist a b))
      (fun _ => (lipschitz_gap_shift _ _).dist_le_mul a b)
  exact hl.continuous

include hm hf in
theorem tendsto_integral_gap (a b : ℝ) :
    Tendsto (fun i => ∫ t in a..b, gap (x i) (shift (y i) t)) l
      (𝓝 (∫ t in a..b, f t)) := by
  have hc := continuous_of_tendsto_gap hm hf
  let g (i : ι) (t : ℝ) := gap (x i) (shift (y i) t)
  have hu : TendstoLocallyUniformly g f l := by
    refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun t => ?_
    have hs : Tendsto Prod.snd (l ×ˢ 𝓝 t) (𝓝 t) := tendsto_snd
    have h₁ : Tendsto (fun p => dist (f p.2) (g p.1 t)) (l ×ˢ 𝓝 t) (𝓝 0) := by
      simpa using ((hc.tendsto t).comp hs).dist ((hf t).comp tendsto_fst)
    have h₂ : Tendsto (fun p => mass (X p.1) * dist t p.2) (l ×ˢ 𝓝 t) (𝓝 0) := by
      simpa using (hm.comp tendsto_fst).mul ((tendsto_const_nhds (x := t)).dist hs)
    rw [tendsto_uniformity_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) ?_ (by simpa using h₁.add h₂)
    intro p
    exact (dist_triangle _ (g p.1 t) _).trans
      (add_le_add le_rfl ((lipschitz_gap_shift _ _).dist_le_mul t p.2))
  have h := tendstoLocallyUniformly_iff_forall_isCompact.mp hu (Set.uIcc a b) isCompact_uIcc
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * |b - a| < ε := by
    have hh : Tendsto (fun t : ℝ => t * |b - a|) (𝓝[>] 0) (𝓝 0) := by
      have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using ht.mul_const |b - a|
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    exact (hpos.and (hh.eventually (gt_mem_nhds hε))).exists
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ hδ] with i hi
  rw [dist_comm, dist_eq_norm_sub, ← intervalIntegral.integral_sub
    (hc.intervalIntegrable ..) ((continuous_gap_shift ..).intervalIntegrable ..)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const ?_).trans_lt hδε
  intro t ht
  rw [← dist_eq_norm_sub]
  exact (hi t (Set.uIoc_subset_uIcc ht)).le

end OAI.NumberTheory.Langlands.BT
