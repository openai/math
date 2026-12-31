module

public import OAI.NumberTheory.Langlands.BLine.Harm
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OAI.NumberTheory.Langlands.BLine.Limits
import OAI.NumberTheory.Langlands.BLine.PSHBasic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Convex.Integral

/-!
# Integrating weak subharmonic functions

Pointwise integrable family with uniformly controlled variations.
Approximate the integral pointwise by WPSH families with common
variation control, then use the limit theorem.
-/

public section

namespace OAI.NumberTheory.Langlands.BLine

open MeasureTheory Filter Topology Set

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]

private lemma pointwise_avg {K : Type*} {C : Set (K → ℝ)} {f : E → K → ℝ}
    (hc : Convex ℝ C) (hf : ∀ e, f e ∈ C) (hi : ∀ z, Integrable (fun e => f e z) μ) :
    (fun z => ∫ e, f e z ∂μ) ∈ closure C := by
  refine mem_closure_iff_nhds.mpr fun s hs => ?_
  rw [nhds_pi] at hs
  obtain ⟨I,t,ht,h⟩ := Filter.mem_pi'.mp hs
  let r (w : K → ℝ) (z : I) := w z
  have hcr : Convex ℝ (r '' C) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
    exact ⟨_, hc hx hy ha hb hab, rfl⟩
  have hir : ∀ z : I, Integrable (fun e => r (f e) z) μ := fun z => hi z

  have hmem : (∫ e, r (f e) ∂μ) ∈ closure (r '' C) :=
    hcr.closure.integral_mem isClosed_closure
      (Eventually.of_forall fun e => subset_closure ⟨_, hf e, rfl⟩)
      (integrable_pi_iff.mpr hir)
  have hn : univ.pi (fun z : I => t z) ∈ 𝓝 (∫ e, r (f e) ∂μ) :=
    set_pi_mem_nhds finite_univ (fun z _ => by rw [eval_integral hir z]; exact ht z)
  obtain ⟨_,hw,x,hx,rfl⟩ := mem_closure_iff_nhds.mp hmem _ hn
  exact ⟨x, h (fun z hz => hw ⟨z,hz⟩ (mem_univ _)), hx⟩

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [IsAlgClosed K] [CompleteSpace K]

/-- Integrate pointwise on all K; only the germ is relevant for WPSH. -/
lemma wpshAt_integral {q : BLine K} {U : Set (BLine K)} (hU : U ∈ 𝓝 q)
    {f : E → K → ℝ} (hf : ∀ e, WPSHOn U (f e))
    (hi : ∀ z, Integrable (fun e => f e z) μ)
    (hb : ∃ M : ℝ, ∀ᶠ p in q.cn ×ˢ q.cn, ∀ e, dist (f e p.1) (f e p.2) ≤ M)
    (hc : ∀ z, pt z ∈ U → ∀ ε > 0, ∀ᶠ y in 𝓝 z, ∀ e, dist (f e y) (f e z) ≤ ε) :
    WPSHAt q (fun z => ∫ e, f e z ∂μ) := by
  let C := {w | WPSHOn U w ∧ ∀ y z M, (∀ e, dist (f e y) (f e z) ≤ M) →
    dist (w y) (w z) ≤ M}
  have convex : Convex ℝ C := by
    rintro x ⟨hx,kx⟩ y ⟨hy,ky⟩ a b ha hb hab
    refine ⟨(hx.const_mul ha).add (hy.const_mul hb), fun z t M h => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.dist_eq]

    rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, ← Real.dist_eq, ← Real.dist_eq]
    exact (add_le_add (mul_le_mul_of_nonneg_left (kx _ _ _ h) ha)
      (mul_le_mul_of_nonneg_left (ky _ _ _ h) hb)).trans (by rw [← add_mul, hab, one_mul])
  let g z := ∫ e, f e z ∂μ
  let l := 𝓝[C] g
  have : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp
    (pointwise_avg convex (fun e => ⟨hf e, fun _ _ _ h => h e⟩) hi)
  have hmem : ∀ᶠ w in l, w ∈ C := self_mem_nhdsWithin
  have close (z : K) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ w in l, dist (w z) (g z) < ε :=
    Metric.tendsto_nhds.mp (show Tendsto (fun w => w z) l (𝓝 (g z)) from
      (continuous_apply z).continuousWithinAt) ε hε
  refine wpshAt_of_tendsto (F := l) (w := id) hU (hmem.mono fun _ h => h.1) ?_ ?_
  · obtain ⟨M,hb⟩ := hb
    obtain ⟨A,ha,B,hb,h⟩ := mem_prod_iff.mp hb
    obtain ⟨z,hz⟩ := Filter.nonempty_of_mem hb
    refine ⟨M + (1 + |g z|), ?_⟩
    filter_upwards [tendsto_fst.eventually hmem,
      tendsto_fst.eventually (close z zero_lt_one), tendsto_snd.eventually ha]
    rintro ⟨w,y⟩ hw hclose hy
    have hm := hw.2 y z M (h (a := (y,z)) ⟨hy,hz⟩)

    change |w y| ≤ _
    rw [← Real.norm_eq_abs, ← dist_zero_right]
    refine (dist_triangle _ _ _).trans (add_le_add hm ?_)
    simpa using (dist_triangle (w z) (g z) 0).trans (add_le_add hclose.le le_rfl)
  · intro z hz
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [tendsto_fst.eventually hmem, tendsto_fst.eventually (close z (half_pos hε)),
      tendsto_snd.eventually (hc _ hz _ (half_pos hε))]
    rintro ⟨w,y⟩ hw hclose hy
    exact (dist_triangle (w y) (w z) (g z)).trans_lt
      ((add_lt_add_of_le_of_lt (hw.2 y z _ hy) hclose).trans_eq (add_halves ε))

end OAI.NumberTheory.Langlands.BLine
