module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JBound.JBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral

/-! Quantitative smooth mean-value formula and jet estimates. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JBound

set_option autoImplicit false
public section
noncomputable section

open Filter Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open Set MeasureTheory

universe u
variable {E F G : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {k : ℕ} {x : E} {A B : ℝ}

open SmoothBranching

lemma lineMap {f g : E → F} (h : JBound k f x A) (hg : JBound k g x A)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    JBound k (fun y => AffineMap.lineMap (f y) (g y) t) x A := by
  simp only [AffineMap.lineMap_apply_module]
  exact ((h.scale (sub_nonneg.mpr ht.2)).add (hg.scale ht.1)).mono (le_of_eq (by ring))

lemma integral {f : E × ℝ → F}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ k f (x,t))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, jnorm k (fun y => f (y,t)) x ≤ A) :
    JBound k (fun y => ∫ t in (0 : ℝ)..1, f (y,t)) x A := by
  simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine ⟨contDiffAt_setIntegral_compact isCompact_Icc hc (by simp),
    jnorm_le_iff.mpr (fun j hj => ?_)⟩
  rw [iteratedFDeriv_setIntegral_compact isCompact_Icc
    (fun t ht => (hc t ht).of_le (Nat.cast_le.mpr hj))]
  exact (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top
    (fun t ht => jnorm_le_iff.mp (h t ht) j hj)).trans (by simp)

lemma plus_center {f : E → F} {a : F} (h : JBound k (fun y => f y - a) x A) :
    ContDiffAt ℝ k f x := by
  simpa only [sub_add_cancel] using h.cd.add (contDiffAt_const (c := a))

variable {f g : E → F} {H : F → G} {a b : F}

/-- Average derivative, quantitative jet bound even with unbounded coordinate offsets. -/
lemma seg_center
    (hf : JBound k (fun y => f y - a) x B) (hg : JBound k (fun y => g y - b) x B)
    (h : ∀ z ∈ segment ℝ (f x) (g x), JBound (k+1) H z A) :
    JBound k (fun y => segDeriv H (f y) (g y)) x (jetFactor k B * A) := by
  let r : E × ℝ → F := fun (y,t) => AffineMap.lineMap (f y) (g y) t
  apply integral (f := fderiv ℝ H ∘ r)
  · intro t ht
    refine (h _ (lineMap_mem_segment ℝ _ _ ht)).der.cd.comp (x,t) (f := r) ?_
    unfold r
    simp only [AffineMap.lineMap_apply_module']
    have u := hf.plus_center.comp (x,t) contDiffAt_fst
    exact (contDiffAt_snd.smul ((hg.plus_center.comp (x,t) contDiffAt_fst).sub u)).add u
  · intro t ht
    have hr : JBound k (fun y => r (y,t) - AffineMap.lineMap a b t) x B :=
      (hf.lineMap hg ht).congr (.of_forall fun y => by
        simp only [r, AffineMap.lineMap_apply_module, smul_sub]; abel)
    exact ((h _ (lineMap_mem_segment ℝ _ _ ht)).der.comp_center (f := fun y => r (y,t))
      _ hr).bound

lemma center_graph {f : E → F} (hf : JBound k f x 1) :
    JBound k (fun y => (y, f y) - (x,0)) x 1 :=
  (subtract.prodMk hf).congr (.of_forall fun _ => Prod.ext rfl (sub_zero _))

omit [NormedSpace ℝ E] in
lemma seg_identity [CompleteSpace G] (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : ∀ z ∈ segment ℝ (f x) (g x), ContDiffAt ℝ 1 H z) :
    (fun y => H (g y) - H (f y)) =ᶠ[𝓝 x]
      fun y => segDeriv H (f y) (g y) (g y - f y) := by
  have : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 1 H (AffineMap.lineMap (f y) (g y) t) :=
    isCompact_Icc.eventually_forall_of_forall_eventually (fun t ht => by
      have hr : ContinuousAt (fun p => AffineMap.lineMap (f p.1) (g p.1) p.2) (x,t) := by
        simp only [AffineMap.lineMap_apply_module']
        have u := ContinuousAt.comp (g := f) (x := (x,t)) hf continuousAt_fst
        have v := ContinuousAt.comp (g := g) (x := (x,t)) hg continuousAt_fst
        exact (continuousAt_snd.smul (v.sub u)).add u
      exact hr.eventually ((h _ (lineMap_mem_segment ℝ _ _ ht)).eventually (by simp)))
  filter_upwards [this] with y hy
  refine (segDeriv_apply_sub ?_).symm
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t, ht, rfl⟩
  exact hy t ht

lemma seg_difference [CompleteSpace G]
    (hf : JBound k (fun y => f y - a) x B) (hg : JBound k (fun y => g y - b) x B)
    (h : ∀ z ∈ segment ℝ (f x) (g x), JBound (k+1) H z A)
    {d : ℝ} (hd : JBound k (fun y => g y - f y) x d) :
    JBound k (fun y => H (g y) - H (f y)) x (2^k * (jetFactor k B * A) * d) :=
  ((hf.seg_center hg h).clm_apply hd).congr
    (seg_identity hf.plus_center.continuousAt hg.plus_center.continuousAt fun z hz =>
      (h z hz).cd.of_le (by exact_mod_cast Nat.succ_pos k))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JBound
