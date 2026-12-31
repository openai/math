module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWide
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideEmbed

/-!
# Appendix to Wide

Riemannian completeness for Wide data in the levels of the main
theorems. We use the standard formulation by sequences and
Riemannian length distance, defining the latter using C¹ curves.
In the body of the proof we don't need this language: we have
directly a uniform metric lower bound.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology

namespace Data

@[expose] public section

def lineElement (d : Data) (x v : V 3) : ℝ :=
  Real.sqrt (v ⬝ᵥ (d.h x *ᵥ v))

/-- Strictly within distance r in the spatial metric. -/
def lengthNear (d : Data) (r : ℝ) (x y : V 3) : Prop :=
  ∃ γ : ℝ → V 3, ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧
    (∫ t in (0:ℝ)..1, d.lineElement (γ t) (deriv γ t)) < r

/-- Completeness, to be used for smooth positive definite spatial metrics. -/
def LengthComplete (d : Data) : Prop :=
  ∀ X : ℕ → V 3, (∀ r > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, d.lengthNear r (X i) (X j)) →
    ∃ x, ∀ r > 0, ∃ N, ∀ i ≥ N, d.lengthNear r (X i) x

end

variable {d : Data}

private lemma speed {B : Type} [TopologicalSpace B] (cont : Continuous d.h)
    {x v : B → V 3} (hx : Continuous x) (hv : Continuous v) :
    Continuous (fun i => d.lineElement (x i) (v i)) :=
  (hv.dotProduct ((cont.comp hx).matrix_mulVec hv)).sqrt

private theorem lengthNear_nhds (cont : Continuous d.h) (x : V 3) {r} (hr : 0 < r) :
    ∀ᶠ y in 𝓝 x, d.lengthNear r y x := by
  let f (y : V 3) (t : ℝ) := d.lineElement (y + t • (x-y)) (x-y)
  have hc : Continuous (Function.uncurry f) :=
    speed cont (continuous_fst.add (continuous_snd.smul (continuous_const.sub continuous_fst)))
      (continuous_const.sub continuous_fst)
  have hc' : Continuous (fun y => ∫ t in (0:ℝ)..1, f y t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hc continuous_const
  have p : (∫ t in (0:ℝ)..1, f x t) < r := by simpa [f, lineElement]
  filter_upwards [(hc'.tendsto x).eventually (gt_mem_nhds p)] with y hy
  refine ⟨fun t => y + t • (x-y), contDiff_const.add (contDiff_id.smul contDiff_const),
    by simp, by simp, ?_⟩
  have eq (t) : deriv (fun t : ℝ => y + t • (x-y)) t = x-y := by
    let L := ContinuousLinearMap.toSpanSingleton ℝ (x-y)
    simpa [L] using ((L.hasFDerivAt (x := t)).hasDerivAt.const_add y).deriv
  simp only [eq]
  exact hy

private theorem dist_bound (cont : Continuous d.h)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ x v, δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (d.h x *ᵥ v))
    {x y ε} (p : d.lengthNear (ε * Real.sqrt δ) x y) :
    dist x y < ε := by
  obtain ⟨γ,c,rfl,rfl,p⟩ := p
  have pos := Real.sqrt_pos.mpr hδ
  have dc : Continuous (deriv γ) :=
    (c.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := 1))
  rw [dist_comm, dist_eq_norm_sub, ← intervalIntegral.integral_deriv_eq_sub
    (fun _ _ => c.differentiable one_ne_zero _) (dc.intervalIntegrable ..)]
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
    (((speed cont c.continuous dc).div_const (Real.sqrt δ)).intervalIntegrable ..)) ?_
  · exact Eventually.of_forall fun t _ => (norm_le_rad _).trans
      ((le_div_iff₀' pos).mpr (Real.le_sqrt_of_sq_le (by
        rw [mul_pow, Real.sq_sqrt hδ.le, rad_sq]; exact h ..)))
  · rw [intervalIntegral.integral_div]
    exact (div_lt_iff₀ pos).mpr p

end Data

public theorem Wide.lengthComplete {j : ℕ} (hj : 4 ≤ j) {d} (hd : Wide j d) :
    d.LengthComplete := by
  let := makeWideAPI
  obtain ⟨δ,hδ,h⟩ := WideAPI.complete hj hd
  have cont := hd.cd.continuous.fst
  intro X hX
  have hc : CauchySeq X := by
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨n,hn⟩ := hX _ (mul_pos he (Real.sqrt_pos.mpr hδ))
    exact ⟨n, fun i hi k hk => Data.dist_bound cont hδ h (hn i hi k hk)⟩
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨x, fun r hr => eventually_atTop.1 (hx.eventually (Data.lengthNear_nhds cont x hr))⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
