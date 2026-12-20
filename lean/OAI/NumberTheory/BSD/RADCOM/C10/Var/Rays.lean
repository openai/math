module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Lip
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Spanning directions

To be Lipschitz in a neighborhood it suffices to test pairs there with
difference in a set of rays that spans. Likewise, continuous right
derivatives in spanning directions suffice for strict differentiability.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Module Filter Topology Set

universe u
variable {E : Type u} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Spans (D : Set E) : Prop where
  smul_mem {x : E} {t : ℝ} : x ∈ D → 0 ≤ t → t • x ∈ D
  span : Submodule.span ℝ D = ⊤

variable [FiniteDimensional ℝ E] {D : Set E} {x : E}

section
variable [PseudoMetricSpace F]

lemma Spans.expand (h : Spans D) (f : E → F) (x : E) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (s : Set E), s ∈ 𝓝 x → ∀ c : ℝ, 0 ≤ c →
        (∀ y ∈ s, ∀ z ∈ s, z - y ∈ D → dist (f z) (f y) ≤ c * dist z y) →
        ∀ᶠ p in 𝓝 (x,x), dist (f p.1) (f p.2) ≤ c * K * dist p.1 p.2 := by
  classical
  obtain ⟨ι, b, hb⟩ : ∃ (ι : Type u) (b : Basis ι ℝ E), ∀ i, b i ∈ D :=
    ⟨_, Basis.ofSpan h.span.ge, fun i => Basis.ofSpan_subset h.span.ge (mem_range_self i)⟩
  let := FiniteDimensional.fintypeBasisIndex b
  let P (i : ι) : E →L[ℝ] E := (b.coord i).toContinuousLinearMap.smulRight (b i)
  refine ⟨1 + ∑ i, ‖P i‖, by positivity, fun s hs c hc hf => ?_⟩
  let g (t : Finset ι) (p : E × E) := p.2 + ∑ i ∈ t, P i (p.1 - p.2)
  have gm (t) : ∀ᶠ p in 𝓝 (x,x), g t p ∈ s := by
    have hg : Continuous (g t) := by unfold g; fun_prop
    exact hg.continuousAt.eventually (by simpa [g] using hs)
  have walk (t : Finset ι) : ∀ᶠ p in 𝓝 (x,x),
      dist (f (g t p)) (f p.2) ≤ c * (∑ i ∈ t, ‖P i‖) * dist p.1 p.2 := by
    induction t using Finset.induction with
    | empty => simp [g]
    | @insert i t hi ih =>
      filter_upwards [ih, gm t, gm (insert i t)] with p hp hm hm'
      rw [Finset.sum_insert hi, mul_add, add_mul]
      refine (dist_triangle ..).trans (add_le_add ?_ hp)
      have he : g (insert i t) p - g t p = P i (p.1 - p.2) := by
        unfold g; rw [Finset.sum_insert hi]; abel
      apply le_trans (b := c * dist (g (insert i t) p) (g t p))
      · rcases le_total 0 (b.coord i (p.1 - p.2)) with hge | hle
        · exact hf _ hm _ hm' (he ▸ h.smul_mem (hb i) hge)
        · rw [dist_comm, dist_comm (g (insert i t) p)]
          apply hf _ hm' _ hm
          rw [← neg_sub, he]
          change -(b.coord i _ • b i) ∈ D
          rw [← neg_smul]
          exact h.smul_mem (hb i) (neg_nonneg.mpr hle)
      · rw [dist_eq_norm, he, mul_assoc, dist_eq_norm]
        exact mul_le_mul_of_nonneg_left ((P i).le_opNorm _) hc
  filter_upwards [walk Finset.univ] with p hp
  have ge : g Finset.univ p = p.1 := by
    unfold g
    change p.2 + ∑ i, b.repr (p.1 - p.2) i • b i = _
    rw [b.sum_repr, add_sub_cancel]
  rw [ge] at hp
  exact hp.trans (by gcongr; simp)

lemma Spans.lipAt_of_bound (h : Spans D) {f : E → F} {s : Set E}
    (hs : s ∈ 𝓝 x) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ y ∈ s, ∀ z ∈ s, z - y ∈ D → dist (f z) (f y) ≤ c * dist z y) :
    LipAt f x := by
  obtain ⟨K, hp, hK⟩ := h.expand f x
  have hv := hK s hs c hc hf
  rw [nhds_prod_eq] at hv
  obtain ⟨t, ht, ht'⟩ := mem_prod_same_iff.mp hv
  exact ⟨t, ht, ⟨c * K, mul_nonneg hc hp.le⟩,
    LipschitzOnWith.of_dist_le_mul fun y hy z hz => ht' (a := (y,z)) ⟨hy, hz⟩⟩

lemma Spans.lipAt_of_drop (h : Spans D) {f : E → F} {s : Set E}
    (hs : s ∈ 𝓝 x) {g : E → ℝ} (hg : LipAt g x)
    (hf : ∀ y ∈ s, ∀ z ∈ s, z - y ∈ D → dist (f z) (f y) ≤ g y - g z) :
    LipAt f x := by
  obtain ⟨t, ht, C, hl⟩ := hg
  refine h.lipAt_of_bound (inter_mem hs ht) C.coe_nonneg fun y hy z hz hd =>
    (hf y hy.1 z hz.1 hd).trans ?_
  rw [dist_comm]
  apply (le_abs_self _).trans
  rw [← Real.dist_eq]
  exact hl.dist_le_mul _ hy.2 _ hz.2

end

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma derivRight_of_shift {f : ℝ → F} {f' : F} {t : ℝ}
    (h : HasDerivWithinAt (fun u => f (t + u)) f' (Ici 0) 0) :
    HasDerivWithinAt f f' (Ici t) t := by
  have h' : HasDerivWithinAt (fun u => f (t + u)) f' (Ici 0)
      ((fun u => u - t) t) := by simpa using h
  simpa [Function.comp_def] using h'.scomp t (h := fun u => u - t)
    ((hasDerivWithinAt_id t (Ici t)).sub_const t)
    (fun u hu => show 0 ≤ u - t from sub_nonneg.mpr hu)

/-- Continuous right derivatives along spanning directions. -/
lemma Spans.strict (h : Spans D) {f : E → F} {df : E → E →L[ℝ] F}
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt f y)
    (hd : ∀ᶠ y in 𝓝 x, ∀ v ∈ D,
      HasDerivWithinAt (fun t : ℝ => f (y + t • v)) (df y v) (Ici 0) 0)
    (hc' : ContinuousAt df x) :
    HasStrictFDerivAt f (df x) x := by
  let g (y) := f y - df x y
  obtain ⟨K, hp, hK⟩ := h.expand g x
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have ht := div_pos hε hp
  obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp
    (hc.and (hd.and (Metric.tendsto_nhds.mp hc' _ ht)))
  have hv (y) (hy : y ∈ Metric.ball x r) (z) (hz : z ∈ Metric.ball x r)
      (hd : z - y ∈ D) : dist (g z) (g y) ≤ ε / K * dist z y := by
    let p (t : ℝ) := y + t • (z - y)
    have pd (t) : HasDerivAt p (z - y) t := by
      simpa [p] using ((hasDerivAt_id t).smul_const (z - y)).const_add y
    have ps {t} (ht : t ∈ Icc (0 : ℝ) 1) : p t ∈ Metric.ball x r :=
      (convex_ball x r).add_smul_sub_mem hy hz ht
    have pg : ContinuousOn (fun t => g (p t)) (Icc 0 1) := by
      intro t ht
      have hg : ContinuousAt g (p t) :=
        (hs (ps ht)).1.sub (df x).continuous.continuousAt
      exact (hg.comp (pd t).continuousAt).continuousWithinAt
    have der (t) (ht : t ∈ Ico (0 : ℝ) 1) :
        HasDerivWithinAt (fun u => g (p u)) ((df (p t) - df x) (z - y)) (Ici t) t := by
      have hd' : HasDerivWithinAt (fun u => f (p u)) (df (p t) (z - y)) (Ici t) t := by
        apply derivRight_of_shift
        simp only [p, add_smul, ← add_assoc]
        exact (hs (ps (Ico_subset_Icc_self ht))).2.1 _ hd
      exact hd'.sub (((df x).hasFDerivAt.comp_hasDerivAt _ (pd t)).hasDerivWithinAt)
    have pb (t) (ht : t ∈ Ico (0 : ℝ) 1) :
        ‖(df (p t) - df x) (z - y)‖ ≤ ε / K * ‖z - y‖ := by
      apply (ContinuousLinearMap.le_opNorm ..).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [← dist_eq_norm]
      exact (hs (ps (Ico_subset_Icc_self ht))).2.2.le
    simpa [p, dist_eq_norm] using norm_image_sub_le_of_norm_deriv_right_le_segment
      pg der pb 1 (right_mem_Icc.mpr zero_le_one)
  filter_upwards [hK _ (Metric.ball_mem_nhds x hr) _ ht.le hv] with p hpg
  have he : f p.1 - f p.2 - df x (p.1 - p.2) = g p.1 - g p.2 := by
    unfold g; rw [map_sub]; abel
  rw [div_mul_cancel₀ _ hp.ne', dist_eq_norm, dist_eq_norm] at hpg
  exact he.symm ▸ hpg

end OAI.NumberTheory.BSD.RADCOM.C10
