module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectDataScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart

/-!
# Constant change of scale and relabeling for maximal developments
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff

attribute [local irreducible] CdWithinAt HasJacWithinAt

/-! ## Normalizing a maximal development -/

section
open SmoothBranching.Extensions

variable {N : Mfd 4} {g : Lor N} {M : Set N} {σ : V 3 → N} {j : ℕ∞ω} {a : ℝ}

public lemma scale_dev (hd : g.DevAt j M σ) (ha : 0 < a) :
    (g.scale (a ^ 2)).DevAt j M σ ∧
    (g.scale (a ^ 2)).data σ = (g.data σ).scale a := by
  have hpos := sq_pos_of_pos ha
  have hdata : (g.scale (a ^ 2)).data σ = (g.data σ).scale a :=
    funext fun x => Lor.scale_data (hd.good _ (hd.mem x)) (hd.spacelike x) ha
  have hcones : (g.scale (a ^ 2)).SameCones g :=
    ⟨rfl, funext fun _ => funext fun _ => propext (g.scale_causal hpos)⟩
  exact ⟨{
    toRegular := hd.toRegular.scale hpos
    ricci x hx := by rw [g.scale_mat, N.ricci_smul hpos.ne', hd.ricci _ hx]
    connected := hd.connected
    cd := hd.cd
    embedding := hd.embedding
    spacelike x := by rw [hdata]; exact (hd.spacelike x).smul hpos
    cauchy := hcones.cauchy.symm ▸ hd.cauchy
  }, hdata⟩

public lemma scale_mg (hm : g.MG M σ) (ha : 0 < a) : (g.scale (a ^ 2)).MG M σ := by
  obtain ⟨hd, hdata⟩ := scale_dev hm.toDev ha
  refine ⟨hd, fun hd' he => ?_⟩
  obtain ⟨hc, hdata'⟩ := scale_dev hd' (inv_pos.mpr ha)
  rw [he, hdata, Data.scale_scale_inv _ ha.ne'] at hdata'
  obtain ⟨f, hf, hf'⟩ := hm.terminal40 hc hdata'
  have h := hf.scale (a ^ 2)
  rw [Lor.scale_scale, ← mul_pow, mul_inv_cancel₀ ha.ne', one_pow, Lor.scale_one] at h
  exact ⟨f, h, hf'⟩

public lemma relabel_det_ne {n : ℕ} {γ : V n ≃ₜ V n}
    (hc : ContDiff ℝ ∞ γ) (hi : ContDiff ℝ ∞ γ.symm) (x : V n) :
    (jac (flat n) (flat n) γ x).det ≠ 0 := by
  have hj := jac_comp x
    ((cdAt_flat_iff.mpr hi.contDiffAt).of_le (by decide))
    ((cdAt_flat_iff.mpr hc.contDiffAt).of_le (by decide))
  rw [γ.symm_comp_self, jac_id] at hj
  exact right_ne_zero_of_mul (by rw [← Matrix.det_mul, ← hj, Matrix.det_one]; exact one_ne_zero)

variable {γ : V 3 ≃ₜ V 3}

lemma pullback_symm (hc : ContDiff ℝ ∞ γ) (hi : ContDiff ℝ ∞ γ.symm) (d : Data) :
    (d.pullback γ).pullback γ.symm = d := by
  funext x
  have h := Coord.pullback_comp (hc.differentiable (by decide) _)
    (hi.differentiable (by decide) x)
  rw [γ.self_comp_symm] at h
  simp only [Coord.pullback_id] at h
  exact Prod.ext (h d.h).symm (h d.k).symm

variable [SurfaceAPI]

public lemma remark_dev (hd : g.DevAt j M σ) (hj : 2 ≤ j) (hle : j ≤ ∞)
    (hc : ContDiff ℝ ∞ γ) (hi : ContDiff ℝ ∞ γ.symm) :
    g.DevAt j M (σ ∘ γ) ∧ g.data (σ ∘ γ) = (g.data σ).pullback γ := by
  have hcd : CdOn (flat 3) (flat 3) j γ univ :=
    cdOn_flat_iff.mpr (hc.of_le hle).contDiffOn
  have hj' : 1 ≤ (2 : ℕ∞ω) := by decide
  have hdata : g.data (σ ∘ γ) = (g.data σ).pullback γ := by
    funext x
    have hσ := (hd.cd.cdAt (x := γ x) univ_mem).of_le hj
    have hγ := (hcd.cdAt (x := x) univ_mem).of_le hj
    simp only [Data.pullback, Coord.pullback, jacmat_eq_jac]
    rw [Lor.data_h, Lor.data_k, Lor.data,
      SurfaceAPI.first_precomp g (hσ.of_le hj') (hγ.of_le hj'),
      SurfaceAPI.dataK_precomp (hd.toRegular.of_le (hj'.trans hj)) hσ hγ
        (hd.mem _) (hd.spacelike _) (relabel_det_ne hc hi _)]
  exact ⟨{
    toVacuum := hd.toVacuum
    cd := hd.cd.comp hcd (mapsTo_univ _ _)
    embedding := hd.embedding.comp γ.isEmbedding
    spacelike x := by
      rw [hdata, Data.h_pullback, Coord.pullback, jacmat_eq_jac]
      exact (hd.spacelike _).pull_of_det_ne (relabel_det_ne hc hi _)
    cauchy := by rw [γ.surjective.range_comp]; exact hd.cauchy
  }, hdata⟩

public lemma remark_mg (hm : g.MG M σ) (hc : ContDiff ℝ ∞ γ) (hi : ContDiff ℝ ∞ γ.symm) :
    g.MG M (σ ∘ γ) := by
  obtain ⟨hd, hdata⟩ := remark_dev hm.toDev (by decide) le_rfl hc hi
  refine ⟨hd, fun hd' he => ?_⟩
  obtain ⟨hd'', hdata'⟩ := remark_dev hd' (by decide) (by decide) hi hc
  rw [he, hdata, pullback_symm hc hi] at hdata'
  obtain ⟨f, hf, hf'⟩ := hm.terminal40 hd'' hdata'
  exact ⟨f, hf, by rw [← hf', Function.comp_assoc, Function.comp_assoc,
    γ.symm_comp_self, Function.comp_id]⟩

/-- Transpose a development back through a length scaling and relabeling,
including maximality as formulated by `Lor.MG`. -/
public theorem normalizeMG (hm : g.MG M σ) (ha : 0 < a) (hc : ContDiff ℝ ∞ γ)
    (hi : ContDiff ℝ ∞ γ.symm) {d : Data} (he : (d.scale a).pullback γ = g.data σ) :
    (g.scale (a⁻¹ ^ 2)).MG M (σ ∘ γ.symm) ∧
    (g.scale (a⁻¹ ^ 2)).data (σ ∘ γ.symm) = d := by
  have hm' := remark_mg hm hi hc
  refine ⟨scale_mg hm' (inv_pos.mpr ha), ?_⟩
  rw [(scale_dev hm'.toDev (inv_pos.mpr ha)).2,
    (remark_dev hm.toDev (by decide) le_rfl hi hc).2,
    ← he, pullback_symm hc hi, Data.scale_scale_inv _ ha.ne']

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star
