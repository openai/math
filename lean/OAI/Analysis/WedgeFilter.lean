module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Wedge filters for meromorphic functions

Approach zero by positive scalar multiples of points near a fixed direction.
A ratio of real-valued functions meromorphic on rays has an eventual
polynomial bound along a residual set of these wedge filters. The sign test
for a single numerator follows from this bound and preconnected wedge
neighborhoods.
-/

noncomputable section

namespace OAI.Analysis

open Filter Topology Set

/-- The filter of approaches to zero along nearby positive rays in direction `b`. -/
@[expose] public def wedgeFilter (b : ℂ) : Filter ℂ :=
  map (fun p : ℝ × ℂ => p.1 • p.2) (𝓝[>] 0 ×ˢ 𝓝 b)

variable {b : ℂ}

public instance : (wedgeFilter b).NeBot := by unfold wedgeFilter; infer_instance

public lemma wedgeFilter_le_nhds : wedgeFilter b ≤ 𝓝 0 :=
  (show Tendsto (fun p : ℝ × ℂ => p.1 • p.2) _ _ from zero_smul ℝ b ▸
    (tendsto_fst.mono_right nhdsWithin_le_nhds).smul tendsto_snd)

public lemma wedgeFilter_le_nhdsNE (hb : b ≠ 0) : wedgeFilter b ≤ 𝓝[≠] 0 := by
  refine le_inf wedgeFilter_le_nhds (le_principal_iff.mpr ?_)
  rw [wedgeFilter, mem_map]
  have h₁ : ∀ᶠ p in (𝓝[>] (0 : ℝ) ×ˢ 𝓝 b), 0 < p.1 := tendsto_fst.eventually self_mem_nhdsWithin
  have h₂ : ∀ᶠ p in (𝓝[>] (0 : ℝ) ×ˢ 𝓝 b), p.2 ≠ 0 :=
    tendsto_snd.eventually (eventually_ne_nhds hb)
  filter_upwards [h₁, h₂] with p hp hp' using smul_ne_zero hp.ne' hp'

private lemma exists_preconnected_mem_wedgeFilter {S : Set ℂ} (h : S ∈ wedgeFilter b) :
    ∃ T ∈ wedgeFilter b, T ⊆ S ∧ IsPreconnected T := by
  let basis := ((nhdsGT_basis (0 : ℝ)).prod (Metric.nhds_basis_ball (x := b))).map
    (fun p => p.1 • p.2)
  obtain ⟨⟨r, s⟩, hrs, sub⟩ := basis.mem_iff.mp h
  exact ⟨_, basis.mem_of_mem hrs, sub,
    (isPreconnected_Ioo.prod (convex_ball b s).isPreconnected).image _ (by fun_prop)⟩

private lemma eventually_mem_closure_nhds (S : Set ℂ) :
    ∀ᶠ b in residual ℂ, b ∈ S → ∀ᶠ c in 𝓝 b, c ∈ closure S := by
  have h : (frontier (closure S))ᶜ ∈ residual ℂ := by
    apply residual_of_dense_open isClosed_frontier.isOpen_compl
    rw [dense_iff_closure_eq, closure_compl, interior_frontier isClosed_closure, compl_empty]
  filter_upwards [h] with b hb hS
  change closure S ∈ 𝓝 b
  rw [← mem_interior_iff_mem_nhds, ← self_sdiff_frontier]
  exact ⟨subset_closure hS, hb⟩

private lemma eventually_mem_wedgeFilter_of_eventually_ray (S : Set ℂ) :
    ∀ᶠ b in residual ℂ, (∀ᶠ t in 𝓝[>] (0 : ℝ), t • b ∈ S) → closure S ∈ wedgeFilter b := by
  obtain ⟨U, basis⟩ := (𝓝[>] (0 : ℝ)).exists_antitone_basis
  let T i := {b : ℂ | ∀ t ∈ U i, t • b ∈ S}
  filter_upwards [eventually_countable_forall.mpr (fun i => eventually_mem_closure_nhds (T i))]
    with b h hb
  obtain ⟨i, hi⟩ := basis.eventually_iff.mp hb
  rw [wedgeFilter, mem_map]
  refine mem_of_superset (prod_mem_prod (basis.mem i) (h i (fun _ ht => hi.2 ht))) ?_
  rintro ⟨t, c⟩ ⟨ht, hc⟩
  have map : MapsTo (t • ·) (T i) S := fun _ hx => hx t ht
  exact map.closure (by fun_prop) hc

public structure RayMeromorphic (f : ℂ → ℝ) : Prop where
  eventually_continuousAt : ∀ᶠ z in 𝓝[≠] 0, ContinuousAt f z
  meromorphicAt_ray (b : ℂ) : MeromorphicAt (fun t : ℝ => f (t • b)) 0

variable {f g : ℂ → ℝ}

@[expose] public def ratioBoundSet (f g : ℂ → ℝ) (n : ℕ) : Set ℂ :=
  {z | g z = 0 ∨ ‖z‖ ^ n * ‖f z‖ ≤ ‖g z‖}

private lemma exists_eventually_ray_ratio_bound (hf : RayMeromorphic f) (hg : RayMeromorphic g) (b : ℂ) :
    ∃ n, ∀ᶠ t in 𝓝[>] (0 : ℝ), t • b ∈ ratioBoundSet f g n := by
  obtain ⟨n, h⟩ := (hf.meromorphicAt_ray b).div (hg.meromorphicAt_ray b)
  have lim := ((tendsto_const_nhds (x := ‖b‖ ^ (n+1))).mul
    (tendsto_id.mul h.continuousAt)).norm
  rw [zero_mul, mul_zero, norm_zero] at lim
  refine ⟨n+1, ?_⟩
  filter_upwards [(lim.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds zero_lt_one)] with t ht
  refine or_iff_not_imp_left.mpr fun hn => ?_
  rw [← div_le_one (norm_pos_iff.mpr hn), norm_smul, mul_pow]
  refine le_trans (le_of_eq ?_) ht
  simp only [id, sub_zero, Pi.div_apply, smul_eq_mul, norm_mul, norm_pow, norm_norm, norm_div]
  rw [pow_succ]; ring

public lemma eventually_ne_zero_residual : ∀ᶠ b in residual ℂ, b ≠ 0 :=
  residual_of_dense_open isClosed_singleton.isOpen_compl (dense_compl_singleton _)

public lemma eventually_exists_wedge_ratio_bound (hf : RayMeromorphic f) (hg : RayMeromorphic g) :
    ∀ᶠ b in residual ℂ, ∃ n, ratioBoundSet f g n ∈ wedgeFilter b := by
  filter_upwards [eventually_countable_forall.mpr (fun n => eventually_mem_wedgeFilter_of_eventually_ray (ratioBoundSet f g n)),
    eventually_ne_zero_residual] with b h hb
  obtain ⟨n, hn⟩ := exists_eventually_ray_ratio_bound hf hg b
  refine ⟨n, ?_⟩
  filter_upwards [h n hn, hf.eventually_continuousAt.filter_mono (wedgeFilter_le_nhdsNE hb),
    hg.eventually_continuousAt.filter_mono (wedgeFilter_le_nhdsNE hb)] with z hz cf cg
  rw [ratioBoundSet, Set.ofPred_or, closure_union] at hz
  rcases hz with hz|hz
  · left
    exact tendsto_nhds_unique_of_frequently_eq cg tendsto_const_nhds
      (mem_closure_iff_frequently.mp hz)
  · right
    exact le_of_tendsto_of_tendsto_of_frequently
      ((continuousAt_id.norm.pow n).mul cf.norm) cg.norm (mem_closure_iff_frequently.mp hz)

/-- A predicate is eventually true or eventually false along the wedge. -/
@[expose] public def WedgeEventuallyDecides (p : ℂ → Prop) (b : ℂ) : Prop :=
  (∀ᶠ z in wedgeFilter b, p z) ∨ ∀ᶠ z in wedgeFilter b, ¬ p z

public lemma rayMeromorphic_const (a : ℝ) : RayMeromorphic (fun _ => a) :=
  ⟨Eventually.of_forall (fun _ => continuousAt_const), fun _ => analyticAt_const.meromorphicAt⟩

public lemma eventually_wedge_decides_pos (hf : RayMeromorphic f) :
    ∀ᶠ b in residual ℂ, WedgeEventuallyDecides (fun z => 0 < f z) b := by
  filter_upwards [eventually_exists_wedge_ratio_bound (rayMeromorphic_const 1) hf, eventually_ne_zero_residual] with b h hb
  obtain ⟨n, hn⟩ := h
  let g z := f z - ‖z‖ ^ n / 2
  have ev : ∀ᶠ z in wedgeFilter b, ContinuousAt g z ∧
      (0 < f z → 0 < g z) ∧ (¬ 0 < f z → g z < 0) := by
    filter_upwards [hn, hf.eventually_continuousAt.filter_mono (wedgeFilter_le_nhdsNE hb),
      (wedgeFilter_le_nhdsNE hb) self_mem_nhdsWithin] with z h cf hz
    have p : 0 < ‖z‖ ^ n := pow_pos (norm_pos_iff.mpr hz) _
    unfold g
    refine ⟨by fun_prop, fun pos => ?_, by intro; linarith⟩
    have l := h.resolve_left pos.ne'
    rw [norm_one, mul_one, Real.norm_of_nonneg pos.le] at l
    linarith
  obtain ⟨T, t, s, c⟩ := exists_preconnected_mem_wedgeFilter ev
  unfold WedgeEventuallyDecides
  by_contra h
  rw [not_or, not_eventually, not_eventually] at h
  obtain ⟨x, hx, tx⟩ := (h.1.and_eventually t).exists
  obtain ⟨y, hy, ty⟩ := (h.2.and_eventually t).exists
  obtain ⟨z, tz, hz⟩ := c.intermediate_value tx ty
    (fun _ h => (s h).1.continuousWithinAt)
    ⟨((s tx).2.2 hx).le, ((s ty).2.1 (not_not.mp hy)).le⟩
  exact ((s tz).2.2 (fun p => ((s tz).2.1 p).ne' hz)).ne hz

end OAI.Analysis
