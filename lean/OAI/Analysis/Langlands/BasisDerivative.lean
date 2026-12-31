module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Continuous partial derivatives along a basis
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Topology Filter
open Asymptotics Set

namespace OAI.Analysis.Langlands

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


lemma hasDerivAt_of_hasLineDerivAt {f : E → F} {y v : E} {t : ℝ} {z : F}
    (h : HasLineDerivAt ℝ f z (y + t • v) v) :
    HasDerivAt (fun s : ℝ ↦ f (y + s • v)) z t := by
  have hh : HasDerivAt (fun s : ℝ ↦ f (y + t • v + s • v)) z (t - t) := by
    rw [sub_self]
    exact h
  simpa [Function.comp_def, add_assoc, ← add_smul] using
    hh.scomp (h := (· - t)) t ((hasDerivAt_id' t).sub_const t)

private lemma littleO_step {f g : E → F} {x v : E}
    (h : ∀ᶠ y in 𝓝 x, HasLineDerivAt ℝ f (g y) y v)
    (hc : ContinuousAt g x) :
    (fun p : E × ℝ ↦ f (p.1 + p.2 • v) - f p.1 - p.2 • g x) =o[𝓝 (x, 0)] Prod.snd := by
  rw [isLittleO_iff]
  intro c hc'
  have ht : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • v) (𝓝 (x,0)) (𝓝 x) := by
    simpa using (by fun_prop :
      Continuous (fun p : E × ℝ ↦ p.1 + p.2 • v)).tendsto (x,0)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually (h.and (Metric.tendsto_nhds.mp hc c hc')))
  refine Metric.eventually_nhds_iff.mpr ⟨r, hr, ?_⟩
  rintro ⟨y,t⟩ hy
  rw [Prod.dist_eq, max_lt_iff] at hy
  let k := fun s : ℝ ↦ f (y + s • v) - s • g x
  have hs (s) (hs : s ∈ Metric.ball (0:ℝ) r) :
      HasDerivAt k (g (y + s • v) - g x) s ∧ ‖g (y + s • v) - g x‖ < c := by
    have hd : dist (y,s) (x,0) < r := by
      rw [Prod.dist_eq]; exact max_lt hy.1 hs
    obtain ⟨h1, h2⟩ := hb hd
    refine ⟨(hasDerivAt_of_hasLineDerivAt h1).sub ?_, by rwa [← dist_eq_norm]⟩
    simpa using (hasDerivAt_id' s).smul_const (g x)
  have hk : ‖k t - k 0‖ ≤ c * ‖t - 0‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le
      (fun s h ↦ (hs s h).1.differentiableAt)
      (fun s h ↦ by rw [(hs s h).1.deriv]; exact (hs s h).2.le)
      (convex_ball _ _) (Metric.mem_ball_self hr) hy.2
  rw [sub_right_comm]
  simpa [k] using hk

variable {ι : Type*} [Fintype ι]

/-- Continuous partial derivatives along directions resolving the identity
imply Fréchet differentiability. The directions need not be independent. -/
lemma hasFDerivAt_of_partials (v : ι → E) (L : ι → E →L[ℝ] ℝ)
    (hL : ∀ y, ∑ i, L i y • v i = y) {f : E → F} {x : E} {g : ι → E → F}
    (h : ∀ i, ∀ᶠ y in 𝓝 x, HasLineDerivAt ℝ f (g i y) y (v i))
    (hc : ∀ i, ContinuousAt (g i) x) :
    HasFDerivAt f (∑ i, (L i).smulRight (g i x)) x := by
  classical
  suffices hs : ∀ s : Finset ι, (fun y ↦
      f (x + ∑ i ∈ s, L i y • v i) - f x - ∑ i ∈ s, L i y • g i x)
      =o[𝓝 0] fun y ↦ y by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    simpa [hL] using hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ht : Tendsto (fun y ↦ (x + ∑ j ∈ s, L j y • v j, L i y)) (𝓝 0) (𝓝 (x,0)) := by
      have hcont : Continuous (fun y ↦ (x + ∑ j ∈ s, L j y • v j, L i y)) := by fun_prop
      simpa using hcont.tendsto 0
    have hstep := ((littleO_step (h i) (hc i)).comp_tendsto ht).trans_isBigO
      ((L i).isBigO_comp (fun y ↦ y) _)
    refine (ih.add hstep).congr_left fun y ↦ ?_
    simp only [Finset.sum_insert hi, Function.comp_apply]
    rw [add_comm (L i y • v i), ← add_assoc x]
    abel

lemma hasFDerivAt_of_basis [FiniteDimensional ℝ E] (b : Module.Basis ι ℝ E)
    {f : E → F} {x : E} {g : ι → E → F}
    (h : ∀ i, ∀ᶠ y in 𝓝 x, HasLineDerivAt ℝ f (g i y) y (b i))
    (hc : ∀ i, ContinuousAt (g i) x) :
    HasFDerivAt f (∑ i, (b.coord i).toContinuousLinearMap.smulRight (g i x)) x :=
  hasFDerivAt_of_partials b _ b.sum_repr h hc

end OAI.Analysis.Langlands
