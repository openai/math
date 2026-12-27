module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Cusp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Frames
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Top column and its derivative
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Filter Topology Matrix VHS
open scoped Matrix.Norms.Operator

variable {ι W : Type} [Fintype ι] [DecidableEq ι]
  [AddCommGroup W] [Module ℂ W]
  {w : ι → ℤ} {B : Matrix ι ι ℂ} {F : ℂ → Fil ι}

private theorem section_through {z : ℂ} (h : HolFilAt w F z) {p : ℤ}
    {x} (hx : x ∈ F z p) :
    ∃ v : ℂ → ι → ℂ, v z = x ∧ AnalyticAt ℂ v z ∧ ∀ᶠ t in 𝓝 z, v t ∈ F t p := by
  obtain ⟨g, hg, he⟩ := h
  let y := (g z)⁻¹ *ᵥ x
  let L : Matrix ι ι ℂ →ₗ[ℂ] (ι → ℂ) := {
    toFun := fun m ↦ m *ᵥ y
    map_add' := fun _ _ ↦ add_mulVec _ _ _
    map_smul' := fun _ _ ↦ smul_mulVec _ _ _
  }
  refine ⟨fun t ↦ g t *ᵥ y, mat_mulVec_inv he.self_of_nhds.isUnit _,
    (L.toContinuousLinearMap.analyticAt _).comp hg, ?_⟩
  filter_upwards [he] with t ht
  exact ht.mulVec_mem_iff.mpr (he.self_of_nhds.mem_iff.mp hx)

/-- If the image of a step is spanned by a differentiable nonzero
column, the derivative is hit by the next step. -/
theorem column_deriv {z : ℂ} (h : GoodAt w B F z) {p : ℤ}
    (s : (ι → ℂ) →ₗ[ℂ] W)
    (c : ℂ → W) (d : W)
    (hd : ∀ e : W →ₗ[ℂ] ℂ, HasDerivAt (fun t ↦ e (c t)) (e d) z)
    (l : W →ₗ[ℂ] ℂ) (hne : l (c z) ≠ 0)
    (hc : ∀ᶠ t in 𝓝 z, (F t p).map s = ℂ ∙ c t) :
    d ∈ (F z (p-1)).map s := by
  obtain ⟨x, hx, hxc⟩ : c z ∈ (F z p).map s := by
    rw [hc.self_of_nhds]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨v, hv, ha, he⟩ := section_through h.hol hx
  have hx' : x ∈ F z (p-1) := by
    obtain ⟨_, _, hg⟩ := h.hol
    exact hg.self_of_nhds.antitone (by omega) hx
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := (F z (p-1)).map s),
    Submodule.mem_dualCoannihilator]
  intro e he'
  rw [Submodule.mem_dualAnnihilator] at he'
  have hv' (k : W →ₗ[ℂ] ℂ) :
      HasDerivAt (fun t ↦ k (s (v t))) (k (s (deriv v z))) z :=
    (k.comp s).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z
      ha.differentiableAt.hasDerivAt
  have hid : (fun t ↦ e (c t) * l (s (v t))) =ᶠ[𝓝 z] fun t ↦ l (c t) * e (s (v t)) := by
    filter_upwards [hc, he] with t ht ht'
    obtain ⟨a, ha'⟩ := Submodule.mem_span_singleton.mp (ht.le ⟨_, ht', rfl⟩)
    rw [← ha', map_smul, map_smul]
    simp only [smul_eq_mul]
    ac_rfl
  have heq := ((hd e).mul (hv' l)).unique (((hd l).mul (hv' e)).congr_of_eventuallyEq hid)
  rw [hv, hxc, he' (c z) ⟨x, hx', hxc⟩, he' (s (deriv v z)) ⟨_, h.horiz p v ha he, rfl⟩] at heq
  simpa [hne] using heq

private theorem uniform_deriv [Module.Finite ℂ W] (c d : ℂ → W)
    (hd : ∀ e : W →ₗ[ℂ] ℂ, ∀ᶠ z in 𝓝 0, HasDerivAt (fun t ↦ e (c t)) (e (d z)) z) :
    ∀ᶠ z in 𝓝 0, ∀ e : W →ₗ[ℂ] ℂ, HasDerivAt (fun t ↦ e (c t)) (e (d z)) z := by
  let b := Module.Free.chooseBasis ℂ (W →ₗ[ℂ] ℂ)
  filter_upwards [eventually_all.mpr fun i ↦ hd (b i)] with z hz e
  rw [← b.sum_repr e]
  simp_rw [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact HasDerivAt.fun_sum fun i _ ↦ (hz i).const_mul _

private theorem high_nhds {P : ℂ → Prop} (h : ∀ᶠ z in high, P z) :
    ∀ᶠ z in high, ∀ᶠ t in 𝓝 z, P t := by
  obtain ⟨N, hN, hsub⟩ := h
  obtain ⟨a, ha⟩ := mem_atTop_sets.mp hN
  refine ⟨_, eventually_gt_atTop a, ?_⟩
  intro z hz
  change ∀ᶠ t in 𝓝 z, P t
  filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with t ht
  exact hsub (ha t.im (le_of_lt ht))

theorem high_column_deriv [Module.Finite ℂ W]
    (h : ∀ᶠ z in high, GoodAt w B F z) {p : ℤ}
    (s : (ι → ℂ) →ₗ[ℂ] W) (c d : ℂ → W)
    (hd : ∀ e : W →ₗ[ℂ] ℂ, ∀ᶠ z in 𝓝 0, HasDerivAt (fun t ↦ e (c t)) (e (d z)) z)
    (hne : c 0 ≠ 0)
    {q : ℂ → ℂ} (hq : Tendsto q high (𝓝 0))
    (he : ∀ z, ∃ a ≠ 0, HasDerivAt q a z)
    (hc : ∀ᶠ z in high, (F z p).map s = ℂ ∙ c (q z)) :
    ∀ᶠ z in high, d (q z) ∈ (F z (p-1)).map s := by
  have : ∃ l : W →ₗ[ℂ] ℂ, l (c 0) ≠ 0 := by
    let b := Module.Free.chooseBasis ℂ W
    by_contra! hn
    apply hne
    exact b.repr.injective (by rw [map_zero]; ext i; exact hn (b.coord i))
  obtain ⟨l, hl⟩ := this
  filter_upwards [h, hq.eventually (uniform_deriv c d hd), high_nhds hc,
    hq.eventually ((hd l).self_of_nhds.continuousAt.eventually_ne hl)] with z hz hdz hcz hlz
  obtain ⟨a, ha, hq'⟩ := he z
  have : a • d (q z) ∈ (F z (p-1)).map s :=
    column_deriv hz s (c ∘ q) _ (fun e ↦ by rw [map_smul]; exact (hdz e).scomp z hq') l hlz hcz
  simpa [ha] using Submodule.smul_mem _ a⁻¹ this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
