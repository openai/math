/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.Analysis.Complex.RemovableSingularity
Copyright (c) 2022 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Depth
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Vertical
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Removal for polynomial growth in depth
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod
open Set Filter Topology Asymptotics

variable {E : Type*} [NormedAddCommGroup E]

lemma Soft.log_little {f : ℂ → E}
    (hf : Soft (𝓝[≠] 0) (fun z => -Real.log ‖z‖) f) :
    f =o[𝓝[≠] (0:ℂ)] (fun z => z⁻¹) := by
  have ht : Tendsto (fun z : ℂ => ‖z‖⁻¹) (𝓝[≠] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  have e : ∀ᶠ z : ℂ in 𝓝[≠] 0, 2 ≤ -Real.log ‖z‖ := by
    simpa [Real.log_inv] using (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 2
  obtain ⟨n,hn⟩ := (Soft.iff e).mp hf
  have o : f =O[𝓝[≠] 0] (fun z => (-Real.log ‖z‖)^n) :=
    isBigO_iff.mpr ⟨1, hn.mono fun _ hx => by rw [one_mul]; exact hx.trans (Real.le_norm_self _)⟩
  refine o.trans_isLittleO (isLittleO_norm_right.mp ?_)
  simp only [norm_inv]
  simpa [Real.log_inv, Function.comp_def] using
    ((Real.isLittleO_pow_log_id_atTop (n := n)).comp_tendsto ht)

variable [NormedSpace ℂ E] [CompleteSpace E]

lemma remove_log {f : ℂ → E} (hf : ∀ᶠ z in 𝓝[≠] 0, AnalyticAt ℂ f z)
    (hg : Soft (𝓝[≠] 0) (fun z => -Real.log ‖z‖) f) :
    ∃ u : ℂ → E, AnalyticAt ℂ u 0 ∧ u =ᶠ[𝓝[≠] 0] f := by
  have h := eventually_nhdsWithin_iff.mp hf
  refine ⟨_, (Complex.differentiableOn_update_limUnder_of_isLittleO
    (f := f) h (fun _ hz => (hz.1 hz.2).differentiableAt.differentiableWithinAt)
      ?_).analyticAt h, ?_⟩
  · simp only [sub_zero]
    exact (hg.sub (.const _)).log_little
  · exact eventually_mem_nhdsWithin.mono fun _ hz => Function.update_of_ne hz _ _

variable {I : Type*} [Fintype I]

omit [Fintype I] in
lemma soft_depth_diag (b : Finset I) (y : I → ℂ) :
    Soft (𝓝[≠] (0:ℂ)) (fun z => -Real.log ‖z‖)
      (fun z => depth b (y + z • (1 : I → ℂ))) := by
  apply soft_depth.mpr
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  intro i _
  by_cases hy : y i = 0
  · exact Soft.self.neg.congr (.of_forall fun _ => by simp [hy])
  · exact Soft.of_tendsto (((continuousAt_const.add continuousAt_id).norm.log
      (by simpa)).tendsto.mono_left nhdsWithin_le_nhds)

lemma remove_depth {b : Finset I} {f : (I → ℂ) → E} {x}
    (hf : ∀ᶠ z in 𝓝[away b] x, AnalyticAt ℂ f z)
    (hg : Soft (𝓝[away b] x) (depth b) f) :
    ∃ u, AnalyticAt ℂ u x ∧ u =ᶠ[𝓝[away b] x] f := by
  refine (vertical_remove 1 ((diag_tendsto b x).eventually hf) ?_).elim
    fun u ⟨ha,eq⟩ => ⟨u,ha, hf.mono fun _ h => eq _ h.continuousAt⟩
  obtain ⟨n,hg⟩ := hg
  filter_upwards [(eventually_nhdsWithin_iff.mp hf).eventually_nhds,
    (eventually_nhdsWithin_iff.mp hg).eventually_nhds] with y hy hgy
  apply remove_log
  · filter_upwards [(diag_tendsto b y).eventually (eventually_nhdsWithin_iff.mpr hy)] with z hz
    exact hz.comp (f := fun w => y + w • 1) (by fun_prop)
  · exact Soft.pull ⟨n, eventually_nhdsWithin_iff.mpr hgy⟩ (diag_tendsto b y)
      (soft_depth_diag b y)

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
